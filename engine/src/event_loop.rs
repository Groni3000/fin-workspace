//! The event loop: one function that drives a strategy through a queue.

use mdata::{HasEnd, HasTimestamp};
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
/// 1. `clock` is set to the event's time, and to a market-data record's span, so log lines
///    carry them.
/// 2. An executor's event goes to the OMS first, so `pf` already holds a fill when... (what
///    the venue says we hold goes to `pf` as is; a market closing or opening goes to the OMS)
/// 3. ...the strategy sees the event and updates what it wants. The timers it asks for go to
///    `queue`. The OMS's own timers (the wait after a reject) go to the OMS only.
/// 4. The OMS closes the gap between what the strategy wants and what's held or working,
///    sending its requests to `queue`.
///
/// A feed error is logged as a warning (diagnostics log), so no strategy has to.
///
/// Returns the OMS and the portfolio as they are at the end.
///
/// The same for a backtest and a live run. Live, where orders go (to the venue, or to a
/// simulator while the data is behind) is the queue's choice, by a
/// [`Liveness`](crate::liveness::Liveness): the loop doesn't know.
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
    Q::Record: HasEnd,
    S: Traded<Q::Record>,
    R: Rms,
{
    let mut timers = Timers::default();
    while !strategy.done() {
        let Some(event) = queue.next_event() else {
            break;
        };
        clock.set(event.ts());
        if let Kind::MarketData(md) = event.kind() {
            clock.set_md(md.timestamp()..md.end());
        }

        match event.kind() {
            Kind::Exec(exec) => oms.on_exec(exec, &mut pf),
            Kind::FeedError(err) => tracing::warn!(error = %err, "feed error"),
            Kind::Timer(Timer::Backoff(instrument)) => oms.on_backoff_over(instrument),
            Kind::Held(instrument, held) => pf.set_holding(*instrument, *held),
            Kind::MarketClosed(instrument) => oms.on_market_closed(instrument),
            Kind::MarketOpen(instrument) => oms.on_market_open(instrument),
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

#[cfg(test)]
mod tests;
