//! What the event loop needs of a strategy.

use std::{error::Error, time::Duration};

use foldhash::HashMap;
use instrid::instruments::Instrument;
use oms::{
    OrderId,
    desired::Desired,
    fill::Fill,
    holding::Holding,
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Timer},
};

use crate::event::{Event, Kind};

/// A strategy the main loop can drive on:
///   - reacts to every event
///   - says what it wants to hold.
///
/// [`on_event`](Traded::on_event) hands each event to its own handler; a strategy writes the
/// handlers it cares about, or `on_event` itself to take every event in one place. Every
/// handler gets `timers`, which takes the timers it wants started; each comes back to
/// [`on_timer`](Traded::on_timer).
///
/// [`Kind::Held`] has no handler here: only a live queue sends it, and a strategy hears it
/// through [`Switched`], run as [`Live`].
///
/// Named `Traded` rather than `Strategy` because strategy structs are usually called `Strategy`.
pub trait Traded<R> {
    /// The position and orders wanted per instrument. Only the strategy writes it.
    fn desired(&self) -> &HashMap<Instrument, Desired>;

    /// Nothing more to do: the event loop stops before the next event. Never, unless a strategy
    /// says so. A strategy wrapping another must pass it on.
    fn done(&self) -> bool {
        false
    }

    /// Hands `event` to its handler. The OMS's own timers never get here: the event loop keeps
    /// them.
    ///
    /// # Panics
    ///
    /// On a [`Kind::Held`]: a strategy that runs against a venue is run as [`Live`].
    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers) {
        match event.kind() {
            Kind::MarketData(md) => self.on_market_data(md, pf, timers),
            Kind::Exec(ExecEvent::Fill(fill)) => self.on_fill(fill, pf, timers),
            Kind::Exec(ExecEvent::Ack(order_id)) => self.on_ack(order_id, pf, timers),
            Kind::Exec(ExecEvent::Reject(order_id, reason)) => {
                self.on_reject(order_id, reason, pf, timers);
            }
            Kind::Exec(ExecEvent::CancelResponse(order_id, cancelled)) => {
                self.on_cancel_response(order_id, *cancelled, pf, timers);
            }
            Kind::Exec(ExecEvent::Expired(instrument, order_id)) => {
                self.on_expired(instrument, order_id, pf, timers);
            }
            Kind::FeedError(error) => self.on_feed_error(error.as_ref(), pf, timers),
            Kind::Timer(Timer::Strategy(key)) => self.on_timer(*key, pf, timers),
            Kind::Timer(Timer::Backoff(_)) => {}
            Kind::MarketClosed(instrument) => self.on_market_closed(instrument, pf, timers),
            Kind::MarketOpen(instrument) => self.on_market_open(instrument, pf, timers),
            Kind::Held(instrument, holding) => panic!(
                "the venue holds {holding} of {instrument}, but only a strategy run as `Live` \
                 hears it"
            ),
        }
    }

    /// Does nothing.
    fn on_market_data(&mut self, _md: &R, _pf: &Portfolio, _timers: &mut Timers) {}

    /// Logs it.
    fn on_fill(&mut self, fill: &Fill, _pf: &Portfolio, _timers: &mut Timers) {
        tracing::info!(fill = ?fill, "Fill");
    }

    /// Logs it.
    fn on_ack(&mut self, order_id: &OrderId, _pf: &Portfolio, _timers: &mut Timers) {
        tracing::info!(order_id = ?order_id, "Ack");
    }

    /// Logs it.
    fn on_reject(
        &mut self,
        order_id: &OrderId,
        reject_reason: &RejectReason,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        tracing::info!(order_id = ?order_id, reject_reason = ?reject_reason, "Reject");
    }

    /// Logs it. `success`: the order was cancelled, rather than already gone.
    fn on_cancel_response(
        &mut self,
        order_id: &OrderId,
        success: bool,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        tracing::info!(order_id = ?order_id, success = ?success, "CancelResponse");
    }

    /// Logs it, and whether `instrument` is one the strategy wants anything of.
    fn on_expired(
        &mut self,
        instrument: &Instrument,
        order_id: &OrderId,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        if self.desired().contains_key(instrument) {
            tracing::info!(instrument = ?instrument, order_id = ?order_id, "Expired");
        } else {
            tracing::info!(
                instrument = ?instrument,
                order_id = ?order_id,
                "UnknownInstrumentOrderExpired"
            );
        }
    }

    /// Logs it.
    fn on_feed_error(&mut self, err: &(dyn Error + Send), _pf: &Portfolio, _timers: &mut Timers) {
        tracing::error!(feed_error = ?err, "FeedError");
    }

    /// Does nothing: the OMS holds new orders by itself, so a strategy can go on saying what it
    /// wants.
    fn on_market_closed(
        &mut self,
        _instrument: &Instrument,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
    }

    /// Does nothing: what is still wanted goes out by itself.
    fn on_market_open(&mut self, _instrument: &Instrument, _pf: &Portfolio, _timers: &mut Timers) {}

    /// Timer `key`, started through `timers`, came due.
    ///
    /// # Panics
    ///
    /// Always: a strategy that starts timers writes this.
    fn on_timer(&mut self, key: u32, _pf: &Portfolio, _timers: &mut Timers) {
        panic!("timer {key} came due, but the strategy has no `on_timer`");
    }
}

/// A strategy that can run against a venue: it hears what the venue holds when the queue
/// switches from the simulator to it, which may happen more than once in a run.
pub trait Switched<R>: Traded<R> {
    /// The portfolio already holds `holding` of `instrument`: what the venue says, not what the
    /// simulator filled.
    fn on_held(
        &mut self,
        instrument: Instrument,
        holding: Holding,
        pf: &Portfolio,
        timers: &mut Timers,
    );
}

/// `S` run against a venue: [`Kind::Held`] goes to its [`Switched::on_held`], everything else
/// to its [`Traded::on_event`].
#[derive(Debug)]
pub struct Live<S>(S);

impl<S> Live<S> {
    pub fn new(strategy: S) -> Self {
        Self(strategy)
    }

    pub fn inner(&self) -> &S {
        &self.0
    }
}

impl<R, S: Switched<R>> Traded<R> for Live<S> {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        self.0.desired()
    }

    fn done(&self) -> bool {
        self.0.done()
    }

    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers) {
        match event.kind() {
            Kind::Held(instrument, holding) => self.0.on_held(*instrument, *holding, pf, timers),
            _ => self.0.on_event(event, pf, timers),
        }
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

#[cfg(test)]
mod tests;
