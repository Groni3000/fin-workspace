//! Over `SimQueue` and something that knows the trading hours: it says when the market closes
//! and opens. The engine knows no hours itself; a queue that does sends the two events, in this
//! order:
//!
//! ```text
//! ... candle, MarketClosed, the session's last candle   (night)   first candle, MarketOpen, candle ...
//! ```

use std::collections::VecDeque;

use engine::{
    event::{Event, EventSource, Kind, Scheduler},
    executor::Executor,
    sim::{MarketExecutor, MarketStopLimitExecutor, SimQueue},
};
use jiff::{SignedDuration, Timestamp};
use mdata::{Candle, HasInstrument, Ohlcv, Tagged};
use oms::{
    manager::Oms,
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Request, RequestSink},
    rms::NaiveRms,
};
use tradeprim::{price::Price, volume::Volume};

use crate::common::{Record, Step, run_resting, run_scripted, spy};

mod last_candle;
mod out_of_hours_reject;
mod resting_orders;

const LATENCY: u64 = 200_000_000;
const REJECT: i64 = 100_000_000;

/// `inner`, plus the market closing before the candles at `last_of_session` and after an
/// [`RejectReason::OutOfTradingHours`], and opening after the next candle.
struct WithHours<Q> {
    inner: Q,
    /// Minutes.
    last_of_session: Vec<i64>,
    closed: bool,
    next: VecDeque<Event<Record>>,
}

impl<Q: EventSource<Record = Record>> EventSource for WithHours<Q> {
    type Record = Record;

    fn next_event(&mut self) -> Option<Event<Record>> {
        if let Some(event) = self.next.pop_front() {
            return Some(event);
        }
        let event = self.inner.next_event()?;
        let ts = event.ts();
        let closed = Event::new(ts, Kind::MarketClosed(spy()));
        match event.kind() {
            Kind::MarketData(_) if self.last_of_session.contains(&(ts / 60_000_000_000)) => {
                self.closed = true;
                self.next.push_back(event);
                return Some(closed);
            }
            Kind::MarketData(_) if self.closed => {
                self.closed = false;
                self.next.push_back(Event::new(ts, Kind::MarketOpen(spy())));
            }
            Kind::Exec(ExecEvent::Reject(_, RejectReason::OutOfTradingHours)) => {
                self.closed = true;
                self.next.push_back(closed);
            }
            _ => {}
        }
        Some(event)
    }
}

impl<Q: EventSource> RequestSink for WithHours<Q> {
    fn submit(&mut self, request: Request) {
        self.inner.submit(request);
    }
}

/// `MarketExecutor`, but the first `left` orders come outside the trading hours.
struct OutOfHours {
    inner: MarketExecutor,
    left: usize,
}

impl Executor for OutOfHours {
    fn on_event<M: Candle + HasInstrument>(
        &mut self,
        event: &Event<M>,
        scheduler: &mut Scheduler<'_, M>,
    ) {
        self.inner.on_event(event, scheduler);
    }

    fn on_request<M>(
        &mut self,
        timestamp: i64,
        request: Request,
        scheduler: &mut Scheduler<'_, M>,
    ) {
        match request {
            Request::SendOrder(order) if self.left > 0 => {
                self.left -= 1;
                let reject = ExecEvent::Reject(order.order_id(), RejectReason::OutOfTradingHours);
                scheduler.push(timestamp + REJECT, Kind::Exec(reject));
            }
            other => self.inner.on_request(timestamp, other, scheduler),
        }
    }
}

/// One-minute candles, flat at `price`, opening at `minute`.
fn candles(candles: &[(i64, &str)]) -> Vec<Result<Record, std::io::Error>> {
    candles
        .iter()
        .map(|(minute, price)| {
            let ts = Timestamp::from_second(minute * 60).expect("valid timestamp");
            let p = Price::from_str_unchecked(price);
            Ok(Tagged::new(
                spy(),
                Ohlcv::new(
                    ts..ts + SignedDuration::from_mins(1),
                    p,
                    p,
                    p,
                    p,
                    Volume::ZERO,
                ),
            ))
        })
        .collect()
}

/// Runs [`Scripted`](crate::common) over `data`, the candles at `last_of_session` being the last
/// of theirs, with the first `refused` orders out of trading hours.
pub fn run_sessions(
    data: &[(i64, &str)],
    last_of_session: &[i64],
    wanted_lots: &[i64],
    refused: usize,
) -> (Vec<String>, Oms, Portfolio) {
    let exec = OutOfHours {
        inner: MarketExecutor::new(LATENCY, LATENCY, LATENCY, LATENCY),
        left: refused,
    };
    let queue = WithHours {
        inner: SimQueue::new(candles(data).into_iter(), exec),
        last_of_session: last_of_session.to_vec(),
        closed: false,
        next: VecDeque::new(),
    };
    run_scripted(queue, wanted_lots, &NaiveRms)
}

/// Runs [`ScriptedResting`](crate::common) the same way; every order is taken.
pub fn run_resting_sessions(
    data: &[(i64, &str)],
    last_of_session: &[i64],
    steps: &[Step],
) -> (Vec<String>, Oms, Portfolio) {
    let exec = MarketStopLimitExecutor::new(LATENCY, LATENCY, LATENCY, LATENCY);
    let queue = WithHours {
        inner: SimQueue::new(candles(data).into_iter(), exec),
        last_of_session: last_of_session.to_vec(),
        closed: false,
        next: VecDeque::new(),
    };
    run_resting(queue, steps, &NaiveRms)
}
