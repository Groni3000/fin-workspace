//! Over `SimQueue` and a venue that refuses the first orders it gets. Otherwise it behaves like
//! `MarketExecutor`, which it wraps.

use engine::{
    event::{Event, Kind, Scheduler},
    executor::Executor,
    sim::{MarketExecutor, SimQueue},
};
use mdata::{Candle, HasInstrument};
use oms::{
    manager::Oms,
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Request},
    rms::NaiveRms,
};

use crate::common::{candles, run_scripted};

mod waits_after_a_reject;

const LATENCY: u64 = 200_000_000;
const REJECT: i64 = 100_000_000;

struct RefusesFirst {
    inner: MarketExecutor,
    /// Orders still to refuse.
    left: usize,
}

impl Executor for RefusesFirst {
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
                let refused = RejectReason::Venue("refused".to_string());
                scheduler.push(
                    timestamp + REJECT,
                    Kind::Exec(ExecEvent::Reject(order.order_id(), refused)),
                );
            }
            other => self.inner.on_request(timestamp, other, scheduler),
        }
    }
}

/// Runs [`Scripted`](crate::common) over one candle a minute opening at `opens`, wanting
/// `wanted_lots`, with the first `refused` orders refused 100 ms after they're sent. Returns its
/// trace, the OMS and the final portfolio.
pub fn run_refused(
    opens: &[&str],
    wanted_lots: &[i64],
    refused: usize,
) -> (Vec<String>, Oms, Portfolio) {
    let ohlc: Vec<[&str; 4]> = opens.iter().map(|o| [*o; 4]).collect();
    let exec = RefusesFirst {
        inner: MarketExecutor::new(LATENCY, LATENCY, LATENCY, LATENCY),
        left: refused,
    };
    run_scripted(
        SimQueue::new(candles(&ohlc).into_iter(), exec),
        wanted_lots,
        &NaiveRms,
    )
}
