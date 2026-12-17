use oms::protocol::Request;

use crate::event::{Event, Scheduler};

// TODO: generic Latency models for executors

/// Marks type as an executor: it fills/cancels/rejects orders.
///
/// `M` is the market-data record it fills on, and the executor says what it needs of one:
/// `impl<M: Candle + HasInstrument> Executor<M> for ...` takes any candle that names its
/// instrument, `impl Executor<Quote> for ...` only that quote.
pub trait Executor<M> {
    fn on_event(&mut self, event: &Event<M>, scheduler: &mut Scheduler<'_, M>);
    /// Never a [`Request::StartTimer`]: the queue keeps timers.
    fn on_request(&mut self, timestamp: i64, request: Request, scheduler: &mut Scheduler<'_, M>);
}
