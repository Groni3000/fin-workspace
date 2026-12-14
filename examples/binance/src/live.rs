//! The engine's event source for a live run: the candles of one symbol from [`feed`], and our
//! orders through [`executor`].
//!
//! A candle's event is stamped with the candle's own time, its open time, as a backtest
//! stamps it, so live and backtest runs over the same candles line up. A report on an order is
//! stamped with Binance's time for it, a timer with the time it came due. Candles, reports and
//! timers aren't ordered with each other: an event older than the last one goes out at the last
//! one's time.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::fmt::{self, Display};
use std::fs::File;
use std::path::PathBuf;
use std::sync::mpsc::RecvTimeoutError;
use std::time::Duration;

use binance_sdk::spot::rest_api::RestApi;
use binance_sdk::spot::websocket_api::WebsocketApiHandle;
use binance_sdk::spot::websocket_streams::WebsocketStreamsHandle;
use engine::event::{Event, EventSource, Kind, Scheduled, Scheduler};
use engine::executor::Executor as _;
use engine::liveness::{Action, Liveness, OnFeed};
use engine::sim::MarketExecutor;
use engine::timers::Pending;
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use jiff::{SignedDuration, Timestamp};
use mdata::ohlcv::Ohlcv;
use mdata::{HasInstrument, HasLastPrice, HasTimestamp, HasVolume, Tagged};
use oms::fill::Fill;
use oms::holding::Holding;
use oms::protocol::{ExecEvent, Request, RequestSink};
use tradeprim::volume::Volume;

use crate::backtest::LATENCY_NS;
use crate::bridge::{self, Bridge};
use crate::executor::{self, Executor, Out, Reply, ToVenue};
use crate::feed::{self, FeedEvent};
use crate::follow;
use crate::journal::Journal;
use crate::notify::NOTIFY_TARGET;
use crate::orders::{self, BoxError};
use crate::profile::Profile;
use crate::rms::Observed;
use crate::user_feed::{self, UserEvent};
use crate::user_stream::Update;

/// Everything the bridge thread sends.
enum Incoming {
    Market(FeedEvent),
    User(UserEvent),
    Venue(Reply),
}

impl From<FeedEvent> for Incoming {
    fn from(event: FeedEvent) -> Self {
        Self::Market(event)
    }
}

impl From<UserEvent> for Incoming {
    fn from(event: UserEvent) -> Self {
        Self::User(event)
    }
}

impl From<Reply> for Incoming {
    fn from(reply: Reply) -> Self {
        Self::Venue(reply)
    }
}

/// The connections a live run needs: market data, the user data stream, and REST for orders.
pub struct Venue {
    pub streams: WebsocketStreamsHandle,
    pub api: WebsocketApiHandle,
    pub client: RestApi,
    /// When an order whose placing got no answer is looked up, after the answer.
    pub resolve_at: Vec<Duration>,
}

impl Venue {
    /// The venue behind a profile, signed with its keys.
    pub fn new(profile: &Profile) -> Result<Self, BoxError> {
        Ok(Self {
            streams: feed::streams(profile.env)?,
            api: profile.env.ws_api(profile.ws_api_builder().build()?),
            client: orders::trading_client(profile)?,
            resolve_at: executor::RESOLVE_AT.to_vec(),
        })
    }
}

/// Where the candles come from.
#[derive(Debug, Clone)]
pub enum Market {
    /// Binance's 1-second candles of `symbol` (as Binance spells it, e.g. `BTCUSDT`), on a
    /// connection kept up by `watchdog`.
    Binance {
        symbol: String,
        watchdog: feed::Watchdog,
    },
    /// A recording, from its first line, and what is written to it after ([`follow`]).
    Recording(PathBuf),
}

/// [`Market`], the recording opened.
enum Opened {
    Binance {
        symbol: String,
        watchdog: feed::Watchdog,
    },
    Recording(File),
}

/// Hands out the candles of one symbol as the feed delivers them, and what happens to our
/// orders.
///
/// - Candles without trades are skipped: they repeat the last price.
/// - A message that doesn't parse is a [`Kind::FeedError`] at the current time.
/// - Gaps and reconnects are logged, nothing more. Candles and pings are the market data's signs
///   of life, for [`Liveness`].
/// - While the user data stream isn't subscribed, the executor refuses orders, and looks up
///   those in flight once it is again. Lost ([`UserEvent::Lost`]), the queue stops.
/// - What it answers a request with itself (a reject) waits behind what has already come in:
///   an OMS answering a reject with a new order mustn't keep the feeds waiting.
/// - Orders go where [`Liveness`] says: to Binance while candles are current, to a simulator
///   ([`MarketExecutor`], as in a backtest) while they are behind. It starts behind. Each
///   order's answers come from where it went. A current candle sends orders to Binance only
///   once the strategy has had every candle that came before it (read at once from a
///   recording, say), the simulator owes nothing and no fill from Binance is waiting to go
///   out, and then a [`Kind::Held`] says what Binance holds: what the journal held at the start
///   and our fills on Binance since. A halt that began while orders went to Binance doesn't
///   switch again when it ends.
/// - A timer, and what the simulator schedules, go out at their time: before a candle that
///   opened later, or once the wall clock is there.
/// - Halted ([`Action::Halt`]), the RMS refuses every order ([`Observed::set_halted`]), and
///   every order in flight is looked up on Binance. Only a current or a late candle ends it,
///   or a ping, as [`Liveness`] says. A lookup that fails while halted is
///   [`Liveness::refresh_failed`].
/// - Told to stop ([`Action::Stop`]), it hands out nothing more: [`LiveQueue::stopped`] says
///   why.
///
/// Dropping it stops the feeds.
pub struct LiveQueue<P = engine::liveness::Defaults> {
    bridge: Bridge<Incoming, ToVenue>,
    executor: Executor,
    liveness: Liveness<P>,
    /// Orders go to Binance; otherwise to `sim`.
    to_binance: bool,
    /// Binance's turn has come: orders go there once the strategy has had this many more
    /// candles (those that came before the current one) and `sim` owes nothing.
    switching: Option<usize>,
    sim: MarketExecutor,
    /// What `sim` has scheduled.
    heap: BinaryHeap<Reverse<Scheduled<Tagged<Ohlcv>>>>,
    seq: u64,
    /// What Binance holds, as far as our fills there say.
    held: HashMap<Instrument, Holding>,
    /// When `liveness` is next told the time, ns.
    next_tick: i64,
    /// Why it stopped.
    stopped: Option<String>,
    /// The last price of each instrument and the free BNB, for the RMS.
    observed: Observed,
    ready: VecDeque<(i64, Kind<Tagged<Ohlcv>>)>,
    /// The executor's answers to requests, out after `ready` and timers that are due.
    answers: VecDeque<(i64, Kind<Tagged<Ohlcv>>)>,
    /// When they come due, by the wall clock, ns.
    timers: Pending,
    /// The time of the last event, ns.
    now: i64,
}

impl<P: OnFeed> LiveQueue<P> {
    /// Starts the candles of `market`, the account's user data feed and the executor, on a
    /// thread of their own. What the RMS needs of what they bring goes into `observed`. With a `journal`, the executor keeps it, and what it holds
    /// is what Binance holds at the start. `liveness` decides where orders go.
    ///
    /// Returns once the user data stream has subscribed and the first candle has come, empty or
    /// not: before that, an order couldn't be followed. Fails if it's told to stop first: by
    /// `liveness`, or as the user data stream is lost.
    pub fn start(
        venue: Venue,
        market: Market,
        user: user_feed::Watchdog,
        observed: Observed,
        journal: Option<Journal>,
        liveness: Liveness<P>,
    ) -> Result<Self, BoxError> {
        let Venue {
            streams,
            api,
            client,
            resolve_at,
        } = venue;
        let market = match market {
            Market::Binance { symbol, watchdog } => Opened::Binance { symbol, watchdog },
            Market::Recording(path) => Opened::Recording(
                File::open(&path).map_err(|e| format!("opening {}: {e}", path.display()))?,
            ),
        };
        let bridge = bridge::spawn(move |events, requests| async move {
            let forever = std::future::pending::<()>;
            let candles = async {
                match market {
                    Opened::Binance { symbol, watchdog } => {
                        feed::run(&streams, &symbol, watchdog, &events, forever()).await;
                    }
                    Opened::Recording(file) => follow::run(file, &events, forever()).await,
                }
            };
            tokio::join!(
                candles,
                user_feed::run(&api, user, &events, forever()),
                executor::serve(&client, requests, &events, &resolve_at),
            );
        })?;
        let mut held = HashMap::new();
        for fill in journal.iter().flat_map(Journal::held) {
            hold(&mut held, &fill);
        }
        let mut queue = Self {
            bridge,
            executor: journal.map_or_else(Executor::new, Executor::with_journal),
            liveness,
            to_binance: false,
            switching: None,
            sim: MarketExecutor::new(LATENCY_NS, LATENCY_NS, LATENCY_NS, LATENCY_NS),
            heap: BinaryHeap::new(),
            seq: 0,
            held,
            next_tick: 0,
            stopped: None,
            observed,
            ready: VecDeque::new(),
            answers: VecDeque::new(),
            timers: Pending::default(),
            now: 0,
        };
        queue.until_up()?;
        Ok(queue)
    }

    fn until_up(&mut self) -> Result<(), String> {
        let (mut subscribed, mut candle) = (false, false);
        while !(subscribed && candle) {
            let wall = wall();
            self.tick(wall);
            if let Some(why) = &self.stopped {
                return Err(format!("before the start: {why}"));
            }
            let wait = u64::try_from(self.next_tick - wall).unwrap_or(0);
            let incoming = match self.bridge.recv_timeout(Duration::from_nanos(wait)) {
                Ok(incoming) => incoming,
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => {
                    return Err("the feeds' thread has ended".to_string());
                }
            };
            match &incoming {
                Incoming::Market(FeedEvent::Kline(_)) => candle = true,
                Incoming::User(UserEvent::Subscribed) => subscribed = true,
                _ => {}
            }
            self.on_incoming(incoming);
        }
        Ok(())
    }

    fn on_incoming(&mut self, incoming: Incoming) {
        let mut out = Out::default();
        match incoming {
            Incoming::Market(event) => self.on_market(event),
            Incoming::User(UserEvent::Invalid { raw, error }) => {
                let error = Box::new(Invalid { raw, error });
                self.ready.push_back((self.now, Kind::FeedError(error)));
            }
            Incoming::User(UserEvent::Update(Update::Balances(free))) => {
                self.observed.on_balances(&free);
            }
            Incoming::User(UserEvent::Lost { blind, reason }) => {
                self.stopped = Some(format!(
                    "user data stream lost: not subscribed for {blind:?}; the last attempt: {reason}"
                ));
            }
            Incoming::User(event) => self.executor.on_user(event, &mut out),
            Incoming::Venue(reply) => self.executor.on_reply(self.now, reply, &mut out),
        }
        self.take(out);
    }

    fn on_market(&mut self, event: FeedEvent) {
        match event {
            FeedEvent::Kline(k) => {
                self.held.entry(k.candle.instrument()).or_default();
                let close = k.close_time + SignedDuration::from_millis(1);
                if let Some(action) = self.liveness.candle(close, Timestamp::now()) {
                    self.on_action(action);
                }
                if k.candle.volume() == Volume::ZERO {
                    return;
                }
                self.observed
                    .set_price(k.candle.instrument(), k.candle.last_price());
                let ts = i64::try_from(k.candle.timestamp().as_nanosecond())
                    .expect("a candle time within the i64-nanosecond range (years 1677..2262)");
                self.ready.push_back((ts, Kind::MarketData(k.candle)));
            }
            FeedEvent::Invalid { raw, error } => {
                let error = Box::new(Invalid { raw, error });
                self.ready.push_back((self.now, Kind::FeedError(error)));
            }
            FeedEvent::Gap(gap) => {
                tracing::warn!(from = %gap.from, until = %gap.until, "candles missed");
            }
            FeedEvent::Reconnecting { reason, after } => {
                tracing::warn!(%reason, after = ?after, "reconnecting");
            }
            FeedEvent::Ping => {
                if let Some(action) = self.liveness.sign_of_life(Timestamp::now()) {
                    self.on_action(action);
                }
            }
        }
    }

    /// The executor's events go out next; its requests go to Binance.
    fn take(&mut self, out: Out) {
        for (ts, event) in out.events {
            if let ExecEvent::Fill(fill) = &event {
                hold(&mut self.held, fill);
            }
            self.ready.push_back((ts, Kind::Exec(event)));
        }
        for request in out.requests {
            if let Err(request) = self.bridge.send(request) {
                panic!("the bridge thread has ended, cannot send {request:?}");
            }
        }
        let why = out.failed_lookups.join("; ");
        if !why.is_empty()
            && let Some(action) = self.liveness.refresh_failed(&why, Timestamp::now())
        {
            self.on_action(action);
        }
    }

    /// Why it stopped handing out events, if it did.
    pub fn stopped(&self) -> Option<&str> {
        self.stopped.as_deref()
    }

    fn on_action(&mut self, action: Action) {
        if matches!(action, Action::Trade | Action::Simulate) && self.observed.halted() {
            self.observed.set_halted(false);
            tracing::info!(target: NOTIFY_TARGET, "halt over: orders go out again");
        }
        match action {
            // Back from a halt that began while orders went to Binance: they still do.
            Action::Trade if self.to_binance => {}
            Action::Trade => {
                let before = self
                    .ready
                    .iter()
                    .filter(|(_, kind)| matches!(kind, Kind::MarketData(_)))
                    .count();
                self.switching = Some(before);
                self.switch_when_owed_nothing();
            }
            Action::Simulate => {
                self.switching = None;
                if self.to_binance {
                    self.to_binance = false;
                    tracing::error!("behind: orders go to the simulator");
                }
            }
            Action::Halt => {
                self.observed.set_halted(true);
                tracing::error!(
                    "halted: no sign of life from market data, orders refused; orders in flight looked up: {}",
                    self.executor.in_flight()
                );
                let mut out = Out::default();
                self.executor.look_up_in_flight(&mut out);
                self.take(out);
            }
            Action::Stop(why) => self.stopped = Some(why),
        }
    }

    /// Orders go to Binance, if that's due, the strategy has had the candles before the
    /// current one, the simulator owes nothing, and no fill from Binance is waiting to go out:
    /// `held` counts it already, and a `Held` ahead of it would have it counted twice.
    fn switch_when_owed_nothing(&mut self) {
        let owes = !self.heap.is_empty()
            || !self.sim.pending_orders().is_empty()
            || self.sim.working_orders().values().any(|w| !w.is_empty());
        let fill_waiting = self
            .ready
            .iter()
            .any(|(_, kind)| matches!(kind, Kind::Exec(ExecEvent::Fill(_))));
        if self.switching != Some(0) || owes || fill_waiting {
            return;
        }
        self.switching = None;
        self.to_binance = true;
        let mut held: Vec<_> = self.held.iter().map(|(i, p)| (*i, *p)).collect();
        held.sort_by_key(|(i, _)| i.to_string());
        for (instrument, holding) in held.into_iter().rev() {
            self.ready
                .push_front((self.now, Kind::Held(instrument, holding)));
        }
        tracing::info!(target: NOTIFY_TARGET, "current: orders go to Binance");
    }

    /// The time `liveness` goes by, once a second.
    fn tick(&mut self, wall: i64) {
        if wall < self.next_tick {
            return;
        }
        self.next_tick = wall + TICK_NS;
        let at = Timestamp::from_nanosecond(wall.into()).expect("i64 nanoseconds are in range");
        if let Some(action) = self.liveness.tick(at) {
            self.on_action(action);
        }
    }
}

/// How often [`Liveness`] is told the time: the silence it notices is up to this late.
const TICK_NS: i64 = 1_000_000_000;

impl<P: OnFeed> EventSource for LiveQueue<P> {
    type Record = Tagged<Ohlcv>;

    /// Blocks until there is something for the engine. `None` once stopped, or if the bridge
    /// thread has ended without saying why (it panicked; dropping the queue resumes the panic).
    fn next_event(&mut self) -> Option<Event<Tagged<Ohlcv>>> {
        loop {
            if self.ready.is_empty() && !self.answers.is_empty() {
                while let Ok(incoming) = self.bridge.try_recv() {
                    self.on_incoming(incoming);
                }
            }
            let wall = wall();
            self.tick(wall);
            if self.stopped.is_some() {
                return None;
            }
            if let Some((ts, kind)) = self.next_ready(wall) {
                if matches!(kind, Kind::MarketData(_))
                    && let Some(left) = &mut self.switching
                {
                    *left = left.saturating_sub(1);
                }
                self.now = self.now.max(ts);
                let event = Event::new(self.now, kind);
                let mut scheduler = Scheduler::new(&mut self.heap, &mut self.seq);
                self.sim.on_event(&event, &mut scheduler);
                self.switch_when_owed_nothing();
                return Some(event);
            }
            let due = [
                self.timers.next_due(),
                self.heap.peek().map(|next| next.0.event().ts()),
                Some(self.next_tick),
            ];
            let first = due.into_iter().flatten().min().expect("the next tick");
            let wait = u64::try_from(first - wall).unwrap_or(0);
            match self.bridge.recv_timeout(Duration::from_nanos(wait)) {
                Ok(incoming) => self.on_incoming(incoming),
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => return None,
            }
        }
    }
}

impl<P> LiveQueue<P> {
    /// What goes out next. A timer or what the simulator scheduled goes before what came in, if
    /// it's earlier; otherwise once the wall clock is there. The executor's answers go last.
    fn next_ready(&mut self, wall: i64) -> Option<(i64, Kind<Tagged<Ohlcv>>)> {
        let by = self.ready.front().map_or(wall, |(ts, _)| *ts);
        let timer = self.timers.next_due().filter(|due| *due <= by);
        let scheduled = self
            .heap
            .peek()
            .map(|next| next.0.event().ts())
            .filter(|ts| *ts <= by);
        match (timer, scheduled) {
            (Some(due), Some(ts)) if due < ts => self.pop_timer(due),
            (_, Some(_)) => {
                let event = self.heap.pop().expect("just peeked").0.as_event();
                Some((event.ts(), event.into_kind()))
            }
            (Some(due), None) => self.pop_timer(due),
            (None, None) => self.ready.pop_front().or_else(|| self.answers.pop_front()),
        }
    }

    fn pop_timer(&mut self, due: i64) -> Option<(i64, Kind<Tagged<Ohlcv>>)> {
        let (at, timer) = self.timers.pop_due(due)?;
        Some((at, Kind::Timer(timer)))
    }
}

/// Orders go to Binance at once, or to the simulator, as [`Liveness`] says; what becomes of
/// them comes back through [`LiveQueue::next_event`]. Timers stay here, counted from the wall clock while orders go to Binance, from the last
/// event's time while they go to the simulator.
impl<P: OnFeed> RequestSink for LiveQueue<P> {
    fn submit(&mut self, req: Request) {
        if let Request::StartTimer(timer, after) = req {
            // Simulated, the run goes by the events' time; on Binance, by the wall clock.
            let from = if self.to_binance { wall() } else { self.now };
            let after = i64::try_from(after.as_nanos()).unwrap_or(i64::MAX);
            self.timers.start(timer, from.saturating_add(after));
            return;
        }
        if !self.to_binance {
            let mut scheduler = Scheduler::new(&mut self.heap, &mut self.seq);
            self.sim.on_request(self.now, req, &mut scheduler);
            return;
        }
        let mut out = Out::default();
        self.executor.submit(self.now, req, &mut out);
        let answers = std::mem::take(&mut out.events);
        self.answers.extend(
            answers
                .into_iter()
                .map(|(ts, event)| (ts, Kind::Exec(event))),
        );
        self.take(out);
    }
}

/// The wall clock, ns.
fn wall() -> i64 {
    i64::try_from(Timestamp::now().as_nanosecond())
        .expect("the wall clock within the i64-nanosecond range (years 1677..2262)")
}

/// A message from a feed that didn't parse.
#[derive(Debug)]
struct Invalid<E> {
    raw: String,
    error: E,
}

impl<E: Display> Display for Invalid<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid message {:?}: {}", self.raw, self.error)
    }
}

impl<E: fmt::Debug + Display> std::error::Error for Invalid<E> {}

/// `held` after `fill`.
fn hold(held: &mut HashMap<Instrument, Holding>, fill: &Fill) {
    let holding = held.entry(fill.instrument()).or_default();
    *holding = holding.after(fill).expect("a position within u64 steps");
}

#[cfg(test)]
mod tests {
    use std::collections::{BinaryHeap, VecDeque};
    use std::time::Duration;

    use engine::event::{EventSource, Kind};
    use engine::liveness::{Action, Defaults, Limits, Liveness};
    use engine::sim::MarketExecutor;
    use engine::timers::Pending;
    use foldhash::{HashMap, HashMapExt};
    use jiff::{SignedDuration, Timestamp};
    use mdata::Tagged;
    use mdata::ohlcv::Ohlcv;
    use oms::fill::Fill;
    use oms::order::OrderBuilder;
    use oms::protocol::ExecEvent;
    use tradeprim::Side;
    use tradeprim::price::Price;
    use tradeprim::quantity::Quantity;
    use tradeprim::volume::Volume;

    use super::{Incoming, LiveQueue, wall};
    use crate::backtest::LATENCY_NS;
    use crate::bridge;
    use crate::executor::{Executor, Out};
    use crate::feed::FeedEvent;
    use crate::instruments;
    use crate::kline::Kline;
    use crate::rms::Observed;

    const LIMITS: Limits = Limits {
        current_within: Duration::from_secs(2),
        behind_after: Duration::from_secs(10),
        silent_after: Duration::from_secs(30),
        give_up_after: Duration::from_secs(600),
    };

    /// A queue on a bridge whose task does nothing: the test hands it what the feeds would.
    fn queue() -> LiveQueue {
        let bridge = bridge::spawn(|_, _| std::future::pending::<()>()).expect("a bridge");
        LiveQueue {
            bridge,
            executor: Executor::new(),
            liveness: Liveness::new(Defaults, LIMITS, Timestamp::now()),
            to_binance: false,
            switching: None,
            sim: MarketExecutor::new(LATENCY_NS, LATENCY_NS, LATENCY_NS, LATENCY_NS),
            heap: BinaryHeap::new(),
            seq: 0,
            held: HashMap::new(),
            next_tick: 0,
            stopped: None,
            observed: Observed::default(),
            ready: VecDeque::new(),
            answers: VecDeque::new(),
            timers: Pending::default(),
            now: 0,
        }
    }

    /// A 1-second BTCUSDT candle that closed `ago`.
    fn candle(ago: SignedDuration) -> Incoming {
        let open = Timestamp::now() - ago - SignedDuration::from_secs(1);
        let price = Price::from_str_unchecked("90000");
        let ohlcv = Ohlcv::new(open, price, price, price, price, Volume::from_units(1));
        let instrument = instruments::btc_usdt().instrument;
        Incoming::Market(FeedEvent::Kline(Kline {
            candle: Tagged::new(instrument, ohlcv),
            close_time: open + SignedDuration::from_millis(999),
            event_time: Timestamp::now(),
            closed: true,
        }))
    }

    fn show(kind: &Kind<Tagged<Ohlcv>>) -> String {
        match kind {
            Kind::MarketData(_) => "candle".to_string(),
            Kind::Exec(ExecEvent::Fill(fill)) => format!("fill {}", fill.quantity().qty()),
            Kind::Held(_, held) => format!("held {held}"),
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn a_halt_that_ends_while_trading_switches_nothing() {
        let mut queue = queue();
        queue.on_incoming(candle(SignedDuration::ZERO));
        assert!(queue.to_binance);
        queue.ready.clear();
        queue.tick(wall() + 31_000_000_000);
        assert!(queue.observed.halted());
        queue.on_incoming(Incoming::Market(FeedEvent::Ping));
        assert!(!queue.observed.halted(), "the ping ends the halt");
        assert!(queue.to_binance);
        let after: Vec<_> = queue.ready.iter().map(|(_, kind)| show(kind)).collect();
        assert!(after.is_empty(), "no second Held: {after:?}");
    }

    /// Orders went to Binance, then the candles fell behind; a fill of an order sent before is
    /// waiting to go out as the candles are current again. `held` counts it already: `Held`
    /// goes after it, or the portfolio counts it twice.
    #[test]
    fn a_fill_from_binance_waiting_holds_the_switch_until_it_is_out() {
        let mut queue = queue();
        queue.on_incoming(candle(SignedDuration::from_mins(1)));
        let instrument = instruments::btc_usdt().instrument;
        let qty = Quantity::from_str_unchecked("0.0002").non_zero().unwrap();
        let order = OrderBuilder::new(instrument, Side::Buy, qty)
            .verify()
            .unwrap()
            .build();
        let price = Price::from_str_unchecked("90000");
        let fill = Fill::new(
            order.order_id(),
            Timestamp::now(),
            instrument,
            Side::Buy,
            qty,
            price,
        );
        let mut out = Out::default();
        out.events.push_back((0, ExecEvent::Fill(fill)));
        queue.take(out);
        queue.on_incoming(candle(SignedDuration::ZERO));
        assert_eq!(queue.liveness.action(), &Action::Trade);
        let events: Vec<_> = (0..4)
            .map(|_| show(queue.next_event().expect("an event").kind()))
            .collect();
        assert_eq!(
            events,
            ["candle", "fill 0.0002", "held 0.0002 at 90000", "candle"]
        );
        assert!(queue.to_binance);
    }
}
