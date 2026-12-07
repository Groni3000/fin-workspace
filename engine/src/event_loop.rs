//! The event loop: one function that drives a strategy through a queue.

use oms::{
    manager::Oms,
    portfolio::Portfolio,
    protocol::{Request, Timer},
    rms::Rms,
};

use crate::{
    event::{EventSource, Kind},
    strategy::{Timers, Traded},
    telemetry::SimClock,
};

/// Runs `strategy` over every event of `queue`, until the queue is empty or the strategy is
/// [done](Traded::done). For each event:
///
/// 1. `clock` is set to the event's time, so log lines carry it.
/// 2. An executor's event goes to the OMS first, so `pf` already holds a fill when... (what
///    the venue says we hold goes to `pf` as is)
/// 3. ...the strategy sees the event and updates what it wants. The timers it asks for go to
///    `queue`. The OMS's own timers (the wait after a reject) go to the OMS only.
/// 4. The OMS closes the gap between what the strategy wants and what's held or working,
///    sending its requests to `queue`.
///
/// A feed error is logged as a warning (diagnostics log), so no strategy has to.
///
/// Returns the OMS and the portfolio as they are at the end.
///
/// Backtests and replays only, for now.
///
/// In live trading real time data can lag. So when we fall behind
/// wall clock, we need to switch to simulated executor and when
/// we get caught back - we switch to live one. That is not present right now.
pub fn run<Q, S, R>(
    queue: &mut Q,
    strategy: &mut S,
    mut oms: Oms,
    mut pf: Portfolio,
    rms: &R,
    clock: &SimClock,
) -> (Oms, Portfolio)
where
    Q: EventSource,
    S: Traded<Q::Record>,
    R: Rms,
{
    let mut timers = Timers::default();
    while !strategy.done() {
        let Some(event) = queue.next_event() else {
            break;
        };
        clock.set(event.ts());

        match event.kind() {
            Kind::Exec(exec) => oms.on_exec(exec, &mut pf),
            Kind::FeedError(err) => tracing::warn!(error = %err, "feed error"),
            Kind::Timer(Timer::Backoff(instrument)) => oms.on_backoff_over(instrument),
            Kind::Held(instrument, position) => pf.set_position(*instrument, *position),
            Kind::MarketData(_) | Kind::Timer(Timer::Strategy(_)) => {}
        }
        // The OMS's own timers are none of the strategy's business.
        if !matches!(event.kind(), Kind::Timer(Timer::Backoff(_))) {
            strategy.on_event(&event, &pf, &mut timers);
            for (key, after) in timers.drain() {
                queue.submit(Request::StartTimer(Timer::Strategy(key), after));
            }
        }

        oms.reconcile(strategy.desired(), &pf, rms, queue);
    }
    (oms, pf)
}
