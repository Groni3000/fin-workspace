use mdata::{Candle, HasInstrument};

use oms::protocol::Request;

use crate::event::{Event, Scheduler};

// TODO: generic Latency models for executors

/// Marks type as an executor: it fills/cancels/rejects orders.
pub trait Executor {
    fn on_event<M: Candle + HasInstrument>(
        &mut self,
        event: &Event<M>,
        scheduler: &mut Scheduler<'_, M>,
    );
    /// Never a [`Request::StartTimer`]: the queue keeps timers.
    fn on_request<M>(&mut self, timestamp: i64, request: Request, scheduler: &mut Scheduler<'_, M>);
}
