//! Whether a feed is current, behind, quiet or silent, and what to do about each.
//!
//! [`Liveness`] is told what arrives and when: candles, other signs of life (a venue's ping),
//! and the time passing. It works out which case we are in; an [`OnFeed`] says what to do
//! about it, as an [`Action`]. The cases:
//!
//! | candles | sign of life | case | default |
//! |---|---|---|---|
//! | closed within [`Limits::current_within`] before arriving | – | [`current`](OnFeed::current) | [`Action::Trade`] |
//! | closed longer than that before arriving | – | [`behind`](OnFeed::behind) | [`Action::Simulate`] |
//! | none for a while | yes | [`quiet`](OnFeed::quiet) | nothing changes |
//! | none | none for [`Limits::silent_after`] | [`silent`](OnFeed::silent) | [`Action::Halt`] |
//! | none | still none [`Limits::give_up_after`] into the halt | [`not_back`](OnFeed::not_back) | [`Action::Stop`] |
//! | none | back, after a halt | [`back`](OnFeed::back) | what it was before the halt |
//!
//! And one the caller reports: halted, the venue couldn't say how our orders stand
//! ([`refresh_failed`](OnFeed::refresh_failed), default [`Action::Stop`]).
//!
//! A candle is a sign of life too. A candle's age is taken as it arrives, from its close: so
//! it is the delivery delay alone, the same for a 1-second candle as for a 15-minute one.
//! Once [`current`](OnFeed::current), a candle is not [`behind`](OnFeed::behind) until it is
//! older than [`Limits::behind_after`]: ages near one limit don't switch back and forth.
//!
//! Nothing here reads a clock or does I/O: the caller passes the times.

use std::time::Duration;

use jiff::Timestamp;

/// What to do with orders.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    /// To the simulator: what the strategy does is not sent anywhere.
    Simulate,
    /// To the venue.
    Trade,
    /// Nowhere: no order goes out, and the venue is asked how ours stand.
    Halt,
    /// End the run with this error.
    Stop(String),
}

/// What to do in each case. Every method has a default; override those you disagree with.
pub trait OnFeed {
    /// A candle arrived `age` after it closed, within [`Limits::current_within`] (or
    /// [`Limits::behind_after`], once current).
    fn current(&mut self, age: Duration) -> Action {
        let _ = age;
        Action::Trade
    }

    /// A candle arrived `age` after it closed: later than the limit, so we are behind.
    fn behind(&mut self, age: Duration) -> Action {
        let _ = age;
        Action::Simulate
    }

    /// No candle for `for_`, but signs of life keep coming. Asked on every
    /// [`tick`](Liveness::tick) while so; `None` changes nothing.
    fn quiet(&mut self, for_: Duration) -> Option<Action> {
        let _ = for_;
        None
    }

    /// No sign of life for `for_`, at least [`Limits::silent_after`].
    fn silent(&mut self, for_: Duration) -> Action {
        let _ = for_;
        Action::Halt
    }

    /// Halted, and still no sign of life `for_` into the halt, at least
    /// [`Limits::give_up_after`].
    fn not_back(&mut self, for_: Duration) -> Action {
        Action::Stop(format!("no sign of life for {for_:?} into the halt"))
    }

    /// A sign of life that is not a candle, `after` the halt began. `before` is what was
    /// done before the halt. A candle decides by itself, as [`current`](OnFeed::current) or
    /// [`behind`](OnFeed::behind).
    fn back(&mut self, after: Duration, before: Action) -> Action {
        let _ = after;
        before
    }

    /// Halted, and the venue couldn't say how our orders stand: `why`.
    fn refresh_failed(&mut self, why: &str) -> Action {
        Action::Stop(format!("halted, and our orders' state is unknown: {why}"))
    }
}

/// Every case as its default.
#[derive(Debug, Clone, Copy, Default)]
pub struct Defaults;

impl OnFeed for Defaults {}

/// The limits, set by whoever knows the feed: none has a default that would fit every feed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// A candle that closed at most this long before it arrived is current.
    pub current_within: Duration,
    /// Once current, a candle is behind only when it closed longer than this before it
    /// arrived. At least [`current_within`](Self::current_within).
    pub behind_after: Duration,
    /// No sign of life for this long: silent.
    pub silent_after: Duration,
    /// Silent for this long after the halt began: not back.
    pub give_up_after: Duration,
}

/// Follows one feed. Starts as [`Action::Simulate`]: no order goes to the venue before a
/// current candle says it may.
#[derive(Debug)]
pub struct Liveness<P> {
    on: P,
    limits: Limits,
    /// The latest action; `Stop` ends everything.
    now: Action,
    /// The latest candle was current (with the hysteresis of `behind_after`).
    caught_up: bool,
    last_life: Timestamp,
    last_candle: Timestamp,
    /// When the halt began, and what was done before it.
    halted: Option<(Timestamp, Action)>,
}

impl<P: OnFeed> Liveness<P> {
    /// Following from `start`: silence and quiet are counted from there.
    ///
    /// # Panics
    ///
    /// If `behind_after` is shorter than `current_within`: a candle in between would be
    /// behind once current and current once behind, switching on every candle.
    pub fn new(on: P, limits: Limits, start: Timestamp) -> Self {
        assert!(
            limits.behind_after >= limits.current_within,
            "behind_after ({:?}) shorter than current_within ({:?})",
            limits.behind_after,
            limits.current_within
        );
        Self {
            on,
            limits,
            now: Action::Simulate,
            caught_up: false,
            last_life: start,
            last_candle: start,
            halted: None,
        }
    }

    /// What is done with orders now.
    pub fn action(&self) -> &Action {
        &self.now
    }

    /// A candle that closed at `close` arrived at `at`. The new action, if it changed.
    pub fn candle(&mut self, close: Timestamp, at: Timestamp) -> Option<Action> {
        if self.stopped() {
            return None;
        }
        self.last_life = at;
        self.last_candle = at;
        let age = since(close, at);
        let limit = if self.caught_up {
            self.limits.behind_after
        } else {
            self.limits.current_within
        };
        self.caught_up = age <= limit;
        let next = if self.caught_up {
            self.on.current(age)
        } else {
            self.on.behind(age)
        };
        self.switch(next, at)
    }

    /// A sign of life that is not a candle, at `at`. The new action, if it changed.
    pub fn sign_of_life(&mut self, at: Timestamp) -> Option<Action> {
        self.last_life = at;
        let (began, before) = self.halted.clone()?;
        let next = self.on.back(since(began, at), before);
        self.switch(next, at)
    }

    /// Halted, the venue couldn't say how our orders stand, at `at`: `why`. The new action, if
    /// it changed. Not halted, nothing changes.
    pub fn refresh_failed(&mut self, why: &str, at: Timestamp) -> Option<Action> {
        if self.now != Action::Halt {
            return None;
        }
        let next = self.on.refresh_failed(why);
        self.switch(next, at)
    }

    /// Time passes: it is `at`. The new action, if it changed.
    pub fn tick(&mut self, at: Timestamp) -> Option<Action> {
        if self.stopped() {
            return None;
        }
        if let Some((began, _)) = &self.halted {
            let halted_for = since(*began, at);
            if halted_for < self.limits.give_up_after {
                return None;
            }
            let next = self.on.not_back(halted_for);
            return self.switch(next, at);
        }
        let silent_for = since(self.last_life, at);
        if silent_for >= self.limits.silent_after {
            let next = self.on.silent(silent_for);
            return self.switch(next, at);
        }
        let quiet_for = since(self.last_candle, at);
        let next = self.on.quiet(quiet_for)?;
        self.switch(next, at)
    }

    fn stopped(&self) -> bool {
        matches!(self.now, Action::Stop(_))
    }

    /// Does `next` from `at` on.
    fn switch(&mut self, next: Action, at: Timestamp) -> Option<Action> {
        if next == self.now {
            return None;
        }
        let before = std::mem::replace(&mut self.now, next.clone());
        self.halted = (next == Action::Halt).then_some((at, before));
        Some(next)
    }
}

/// How long from `from` to `to`; nothing if `to` is earlier (a clock behind the venue's).
fn since(from: Timestamp, to: Timestamp) -> Duration {
    Duration::try_from(to.duration_since(from)).unwrap_or(Duration::ZERO)
}
