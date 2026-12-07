//! What the event loop needs of a strategy.

use std::time::Duration;

use foldhash::HashMap;
use instrid::instruments::Instrument;
use oms::{desired::Desired, portfolio::Portfolio};

use crate::event::Event;

/// A strategy the main loop can drive on:
///   - reacts to every event
///   - says what it wants to hold.
///
/// Named `Traded` rather than `Strategy` because strategy structs are usually called `Strategy`.
pub trait Traded<R> {
    /// `timers` takes the timers it wants started; each comes back as a
    /// [`Kind::Timer`](crate::event::Kind::Timer) event.
    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers);

    /// The position and orders wanted per instrument. Only the strategy writes it.
    fn desired(&self) -> &HashMap<Instrument, Desired>;

    /// Nothing more to do: the event loop stops before the next event. Never, unless a strategy
    /// says so. A strategy wrapping another must pass it on.
    fn done(&self) -> bool {
        false
    }
}

/// The timers a strategy asks for during one event. Only a list: the event loop starts them.
#[derive(Debug, Default)]
pub struct Timers {
    asked: Vec<(u32, Duration)>,
}

impl Timers {
    /// Timer `key` comes due `after` from now. Starting a key that is already pending replaces
    /// it.
    pub fn start(&mut self, key: u32, after: Duration) {
        self.asked.push((key, after));
    }

    /// What was asked, in order.
    pub(crate) fn drain(&mut self) -> impl Iterator<Item = (u32, Duration)> + '_ {
        self.asked.drain(..)
    }
}
