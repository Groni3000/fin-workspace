//! The engine's event source for a live run: the candles of one symbol from [`feed`], and our
//! orders through [`executor`].
//!
//! A candle's event is stamped with the candle's own time, its open time, as a backtest
//! stamps it, so live and backtest runs over the same candles line up. A report on an order is
//! stamped with Binance's time for it, a timer with the time it came due. Candles, reports and
//! timers aren't ordered with each other: an event older than the last one goes out at the last
//! one's time.

use std::collections::VecDeque;
use std::fmt::{self, Display};
use std::sync::mpsc::RecvTimeoutError;
use std::time::Duration;

use binance_sdk::spot::rest_api::RestApi;
use binance_sdk::spot::websocket_api::WebsocketApiHandle;
use binance_sdk::spot::websocket_streams::WebsocketStreamsHandle;
use engine::event::{Event, EventSource, Kind};
use engine::timers::Pending;
use jiff::Timestamp;
use mdata::ohlcv::Ohlcv;
use mdata::{HasInstrument, HasLastPrice, HasTimestamp, HasVolume, Tagged};
use oms::protocol::{Request, RequestSink};
use tradeprim::volume::Volume;

use crate::bridge::{self, Bridge};
use crate::executor::{self, Executor, Out, Reply, ToVenue};
use crate::feed::{self, FeedEvent};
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

/// Hands out the candles of one symbol as the feed delivers them, and what happens to our
/// orders.
///
/// - Candles without trades are skipped: they repeat the last price.
/// - A message that doesn't parse is a [`Kind::FeedError`] at the current time.
/// - Gaps and reconnects are logged, nothing more. Market data down for the watchdog's
///   `down_after` is an error, and its coming back a line for the notifications.
/// - [`FeedEvent::Lost`] and [`UserEvent::Lost`] panic: without market data, or without the
///   stream that follows our orders, the run can't go on.
/// - What it answers a request with itself (a reject) waits behind what has already come in:
///   an OMS answering a reject with a new order mustn't keep the feeds waiting.
/// - A timer comes due its duration after it was started, by the wall clock, and goes out
///   once what has already come in is out.
///
/// Dropping it stops the feeds.
pub struct LiveQueue {
    bridge: Bridge<Incoming, ToVenue>,
    executor: Executor,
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

impl LiveQueue {
    /// Starts the feed of `symbol` (as Binance spells it, e.g. `BTCUSDT`), the account's user
    /// data feed and the executor, on a thread of their own. What the RMS needs of what they
    /// bring goes into `observed`. With a `journal`, the executor keeps it.
    ///
    /// Returns once the user data stream has subscribed and the first candle has come, empty or
    /// not: before that, an order couldn't be followed. Fails if a feed gives up first, after
    /// its watchdog's `give_up`.
    pub fn start(
        venue: Venue,
        symbol: String,
        market: feed::Watchdog,
        user: user_feed::Watchdog,
        observed: Observed,
        journal: Option<Journal>,
    ) -> Result<Self, BoxError> {
        let Venue {
            streams,
            api,
            client,
            resolve_at,
        } = venue;
        let bridge = bridge::spawn(move |events, requests| async move {
            let forever = std::future::pending::<()>;
            tokio::join!(
                feed::run(&streams, &symbol, market, &events, forever()),
                user_feed::run(&api, user, &events, forever()),
                executor::serve(&client, requests, &events, &resolve_at),
            );
        })?;
        let mut queue = Self {
            bridge,
            executor: journal.map_or_else(Executor::new, Executor::with_journal),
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
            let incoming = self
                .bridge
                .recv()
                .map_err(|_| "the feeds' thread has ended".to_string())?;
            match &incoming {
                Incoming::Market(FeedEvent::Lost { blind, reason }) => {
                    return Err(format!(
                        "market data lost before the start: no candle for {blind:?}; the last attempt: {reason}"
                    ));
                }
                Incoming::User(UserEvent::Lost { blind, reason }) => {
                    return Err(format!(
                        "user data stream lost before the start: not subscribed for {blind:?}; the last attempt: {reason}"
                    ));
                }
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
            Incoming::User(event) => self.executor.on_user(event, &mut out),
            Incoming::Venue(reply) => self.executor.on_reply(self.now, reply, &mut out),
        }
        self.take(out);
    }

    fn on_market(&mut self, event: FeedEvent) {
        match event {
            FeedEvent::Kline(k) => {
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
            FeedEvent::Down { blind } => {
                tracing::error!("market data down: no candle for {}s", blind.as_secs());
            }
            FeedEvent::Back { after } => {
                tracing::info!(target: NOTIFY_TARGET, "market data back after {}s", after.as_secs());
            }
            FeedEvent::Lost { blind, reason } => {
                panic!("market data lost: no candle for {blind:?}; the last attempt: {reason}")
            }
        }
    }

    /// The executor's events go out next; its requests go to Binance.
    fn take(&mut self, out: Out) {
        for (ts, event) in out.events {
            self.ready.push_back((ts, Kind::Exec(event)));
        }
        for request in out.requests {
            if let Err(request) = self.bridge.send(request) {
                panic!("the bridge thread has ended, cannot send {request:?}");
            }
        }
    }
}

impl EventSource for LiveQueue {
    type Record = Tagged<Ohlcv>;

    /// Blocks until there is something for the engine. `None` if the bridge thread has ended
    /// without saying why (it panicked; dropping the queue resumes the panic).
    fn next_event(&mut self) -> Option<Event<Tagged<Ohlcv>>> {
        loop {
            if self.ready.is_empty() && !self.answers.is_empty() {
                while let Ok(incoming) = self.bridge.try_recv() {
                    self.on_incoming(incoming);
                }
            }
            let next = self
                .ready
                .pop_front()
                .or_else(|| {
                    let (at, timer) = self.timers.pop_due(wall())?;
                    Some((at, Kind::Timer(timer)))
                })
                .or_else(|| self.answers.pop_front());
            if let Some((ts, kind)) = next {
                self.now = self.now.max(ts);
                return Some(Event::new(self.now, kind));
            }
            let incoming = match self.timers.next_due() {
                None => self.bridge.recv().ok()?,
                Some(due) => {
                    let wait = u64::try_from(due - wall()).unwrap_or(0);
                    match self.bridge.recv_timeout(Duration::from_nanos(wait)) {
                        Ok(incoming) => incoming,
                        Err(RecvTimeoutError::Timeout) => continue,
                        Err(RecvTimeoutError::Disconnected) => return None,
                    }
                }
            };
            self.on_incoming(incoming);
        }
    }
}

/// Orders go to Binance at once; what becomes of them comes back through
/// [`LiveQueue::next_event`]. Timers stay here.
impl RequestSink for LiveQueue {
    fn submit(&mut self, req: Request) {
        if let Request::StartTimer(timer, after) = req {
            let after = i64::try_from(after.as_nanos()).unwrap_or(i64::MAX);
            self.timers.start(timer, wall().saturating_add(after));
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
