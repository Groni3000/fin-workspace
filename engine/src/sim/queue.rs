use std::{cmp::Reverse, collections::BinaryHeap, error::Error, iter::Peekable};

use mdata::{Candle, HasInstrument, HasTimestamp, MarketData};
use oms::protocol::{Request, RequestSink, Timer};

use crate::{
    event::{Event, EventSource, Kind, Scheduled, Scheduler},
    executor::Executor,
    merge::{NextRecord, scheduled_first},
    timers::Pending,
};

/// Backtest event queue: one market-data stream merged with what a simulated
/// executor schedules (acks, fills, rejects, ...) and the timers that come due.
///
/// Works over any [`MarketData`] stream whose records are [`Candle`] +
/// [`HasInstrument`], which is what the simulated executors fill against.
///
/// Ordering rules (the first two are [`scheduled_first`]'s):
/// - the earliest timestamp goes first;
/// - on a tie, the scheduled event goes before the market data, so an ack or fill
///   reaches the strategy before the candle that comes at the same time;
/// - scheduled events with the same timestamp go out in the order they were scheduled;
/// - a timer is scheduled too, due its duration after the time it was started at; on a tie it
///   goes after the executor's events;
/// - no timer comes due after the market data has ended: a strategy that starts a timer on
///   every timer would never end otherwise;
/// - a feed error goes out at the current time, without moving the clock;
/// - an event without a time of its own, before the first one with a time, is stamped 0
///   (1970-01-01);
/// - time never goes backwards: a market-data record older than the current time panics.
///
/// Every event is shown to the executor before it is returned.
pub struct SimQueue<MD: MarketData, E> {
    now: i64,
    seq: u64,
    md: Peekable<MD>,
    heap: BinaryHeap<Reverse<Scheduled<MD::Record>>>,
    timers: Pending,
    exec: E,
}

impl<MD: MarketData, E> SimQueue<MD, E> {
    /// Starts at time 0: the first event sets the clock.
    pub fn new(md: MD, exec: E) -> Self {
        Self {
            now: 0,
            seq: 0,
            md: md.peekable(),
            heap: BinaryHeap::new(),
            timers: Pending::default(),
            exec,
        }
    }

    /// Timestamp (nanos) of the last event handed out.
    pub fn now(&self) -> i64 {
        self.now
    }

    /// Sequence number the next scheduled event will get.
    pub fn seq(&self) -> u64 {
        self.seq
    }

    /// Events the executor has scheduled and that haven't gone out yet.
    pub fn heap(&self) -> &BinaryHeap<Reverse<Scheduled<MD::Record>>> {
        &self.heap
    }
}

fn nanos<T: HasTimestamp>(record: &T) -> i64 {
    i64::try_from(record.timestamp().as_nanosecond())
        .expect("market-data timestamp outside the i64-nanosecond range (years 1677..2262)")
}

impl<MD, E> EventSource for SimQueue<MD, E>
where
    MD: MarketData,
    MD::Record: Candle + HasInstrument,
    MD::Error: Error + Send + 'static,
    E: Executor,
{
    type Record = MD::Record;

    fn next_event(&mut self) -> Option<Event<Self::Record>> {
        // peek at both: md and scheduled events
        let next_record = match self.md.peek() {
            Some(Ok(record)) => NextRecord::At(nanos(record)),
            // A feed error goes out at the current time.
            Some(Err(_)) => NextRecord::At(self.now),
            None => NextRecord::End,
        };
        if next_record == NextRecord::End {
            self.timers.clear();
        }
        let heap_ts = self.heap.peek().map(|next| next.0.event().ts());
        let timer_ts = self.timers.next_due();
        let timer_first = timer_ts.is_some_and(|timer| heap_ts.is_none_or(|heap| timer < heap));
        let scheduled = if timer_first { timer_ts } else { heap_ts };

        if scheduled.is_none() && next_record == NextRecord::End {
            return None;
        }

        // event extraction
        let event = if scheduled_first(scheduled, next_record) && timer_first {
            let (at, timer) = self
                .timers
                .pop_due(scheduled.expect("a timer"))
                .expect("due");
            self.now = at;
            Event::new(at, Kind::Timer(timer))
        } else if scheduled_first(scheduled, next_record) {
            let event = self.heap.pop().expect("just peeked").0.as_event();
            assert!(
                event.ts() >= self.now,
                "scheduled event at {} is before now ({}): {:?}",
                event.ts(),
                self.now,
                event
            );
            self.now = event.ts();
            event
        } else {
            match self.md.next().expect("just peeked") {
                Ok(record) => {
                    let ts = nanos(&record);
                    assert!(
                        ts >= self.now,
                        "market data at {} is before now ({}): {:?}",
                        ts,
                        self.now,
                        record
                    );
                    self.now = ts;
                    Event::new(ts, Kind::MarketData(record))
                }
                Err(err) => Event::new(self.now, Kind::FeedError(Box::new(err))),
            }
        };

        // limits what executor can do
        let mut scheduler = Scheduler::new(&mut self.heap, &mut self.seq);
        self.exec.on_event(&event, &mut scheduler);
        Some(event)
    }
}

/// A request reaches the executor at the current time; a timer stays here.
impl<MD: MarketData, E: Executor> RequestSink for SimQueue<MD, E> {
    fn submit(&mut self, req: Request) {
        if let Request::StartTimer(timer, after) = req {
            self.start(timer, after);
            return;
        }
        let mut scheduler = Scheduler::new(&mut self.heap, &mut self.seq);
        self.exec.on_request(self.now, req, &mut scheduler);
    }
}

impl<MD: MarketData, E> SimQueue<MD, E> {
    fn start(&mut self, timer: Timer, after: std::time::Duration) {
        let after = i64::try_from(after.as_nanos()).unwrap_or(i64::MAX);
        self.timers.start(timer, self.now.saturating_add(after));
    }
}

#[cfg(test)]
mod tests;
