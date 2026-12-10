//! The live queue over the real feed and a local fake server.

mod common;
mod log_lines;

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::{Duration, Instant};

use binance_example::feed::{self, Watchdog};
use binance_example::instruments;
use binance_example::live::{LiveQueue, Market, Venue};
use binance_example::orders::BoxError;
use binance_example::rms::Observed;
use binance_example::user_feed;
use binance_sdk::config::{
    ConfigurationRestApi, ConfigurationWebsocketApi, ConfigurationWebsocketStreams,
};
use binance_sdk::spot::{SpotRestApi, SpotWsApi, SpotWsStreams};
use common::rest::{Answer, Rest};
use common::{
    A_WHILE, Command, Connection, SESSION_STATUS, SOON, Server, Temp, USER_DATA_SUBSCRIBE,
    candle_at, trade_at, unreachable_url,
};
use engine::event::{EventSource, Kind};
use engine::liveness::{Defaults, Limits, Liveness};
use mdata::{HasTimestamp, HasVolume};
use oms::order::OrderBuilder;
use oms::protocol::{ExecEvent, RejectReason, Request, RequestSink, Timer};
use tokio::runtime::Runtime;
use tradeprim::Side;
use tradeprim::position::{NonZeroQuantity, Position};

/// Replaces a connection silent for a second.
const WATCHDOG: Watchdog = Watchdog {
    silence: Duration::from_secs(1),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
};

/// Never gives up within a test.
/// The template's limits for testnet's 1-second candles.
const TESTNET: Limits = Limits {
    current_within: Duration::from_secs(2),
    behind_after: Duration::from_secs(10),
    silent_after: Duration::from_secs(30),
    give_up_after: Duration::from_secs(10 * 60),
};

const PATIENT: user_feed::Watchdog = user_feed::Watchdog {
    check_every: Duration::from_secs(60),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(600),
    down_after: Duration::from_secs(600),
};

/// 2026-11-26T01:46:05Z, [`candle_at`]'s zero, in ns.
const T0: i64 = 1_795_657_565_000_000_000;
const SEC: i64 = 1_000_000_000;

/// Market data from `market`, the user data stream from `user`, REST from `rest` (nowhere if
/// `None`, so an order's answer says nothing).
fn venue(market: String, user: String, rest: Option<String>) -> Venue {
    let nowhere = Runtime::new().unwrap().block_on(unreachable_url());
    let streams = ConfigurationWebsocketStreams::builder()
        .ws_url(market)
        .reconnect_delay(100)
        .build()
        .unwrap();
    let api = ConfigurationWebsocketApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .ws_url(user)
        .build()
        .unwrap();
    let client = ConfigurationRestApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .base_path(rest.unwrap_or_else(|| nowhere.replace("ws://", "http://")))
        .build()
        .unwrap();
    Venue {
        streams: SpotWsStreams::from_config(streams),
        api: SpotWsApi::from_config(api),
        client: SpotRestApi::from_config(client),
        resolve_at: binance_example::executor::RESOLVE_AT.to_vec(),
    }
}

/// How many of these tests run at once. Each starts SDK clients and runtimes of its own:
/// all at once, on a machine busy right after a build, connecting took over 2 s.
const AT_ONCE: usize = 4;

/// One of [`AT_ONCE`] places, held for as long as a test runs against a fake Binance.
struct Slot;

static TAKEN: Mutex<usize> = Mutex::new(0);
static FREED: Condvar = Condvar::new();

impl Slot {
    fn take() -> Self {
        let mut taken = TAKEN.lock().unwrap_or_else(PoisonError::into_inner);
        while *taken >= AT_ONCE {
            taken = FREED.wait(taken).unwrap_or_else(PoisonError::into_inner);
        }
        *taken += 1;
        Self
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        *TAKEN.lock().unwrap_or_else(PoisonError::into_inner) -= 1;
        FREED.notify_one();
    }
}

/// Binance's side, once the queue is up.
struct Binance {
    _slot: Slot,
    _runtime: Runtime,
    server: Server,
    market: Connection,
    user: Connection,
}

/// Starts the queue against a fake Binance, playing Binance's side on another thread until the
/// queue is up: both streams subscribed, and a first candle, an empty one (not handed out).
fn started(observed: Observed, rest: Option<String>) -> (LiveQueue, Binance) {
    let (queue, binance) = start(Some(candle_at(0)), observed, rest);
    (queue.unwrap(), binance)
}

/// Starts the queue against a fake Binance that subscribes both streams and then sends `first`.
/// Every candle is current: orders go to Binance from the first.
fn start(
    first: Option<String>,
    observed: Observed,
    rest: Option<String>,
) -> (Result<LiveQueue, BoxError>, Binance) {
    let (queue, binance) = start_watched(
        first,
        observed,
        rest,
        WATCHDOG,
        PATIENT,
        common::always_current(),
    );
    (queue.map(holding_nothing), binance)
}

/// Its first event says Binance holds nothing: orders go there from the first candle.
fn holding_nothing(mut queue: LiveQueue) -> LiveQueue {
    let held = queue.next_event().unwrap();
    assert!(
        matches!(held.kind(), Kind::Held(_, Position::Flat)),
        "{held:?}"
    );
    queue
}

/// [`started`], judging candles as Binance's 1-second ones are: [`candle_at`]'s are days old,
/// so orders go to the simulator.
fn started_behind(rest: Option<String>) -> (LiveQueue, Binance) {
    started_judging(rest, TESTNET)
}

/// [`started_behind`], judging candles by `limits`.
fn started_judging(rest: Option<String>, limits: Limits) -> (LiveQueue, Binance) {
    let liveness = Liveness::new(Defaults, limits, jiff::Timestamp::now());
    let (queue, binance) = start_watched(
        Some(candle_at(0)),
        Observed::default(),
        rest,
        WATCHDOG,
        PATIENT,
        liveness,
    );
    (queue.unwrap(), binance)
}

/// A candle with trades that closed just now: current.
fn current_trade() -> String {
    trade_at(just_closed())
}

/// The [`candle_at`] second of the candle that closed last, by the wall clock.
fn just_closed() -> i64 {
    let now_ms = jiff::Timestamp::now().as_millisecond();
    (now_ms - T0 / 1_000_000) / 1000 - 1
}

/// [`start`], with the market data watched by `watchdog`, the user data stream by `user`, and
/// orders sent where `liveness` says.
fn start_watched(
    first: Option<String>,
    observed: Observed,
    rest: Option<String>,
    watchdog: Watchdog,
    user: user_feed::Watchdog,
    liveness: Liveness<Defaults>,
) -> (Result<LiveQueue, BoxError>, Binance) {
    log_lines::listen_everywhere();
    let slot = Slot::take();
    let runtime = Runtime::new().unwrap();
    let mut server = runtime.block_on(Server::start());
    let url = server.url.clone();
    let handle = runtime.handle().clone();
    let binance = std::thread::spawn(move || {
        handle.block_on(async move {
            let (mut market, mut user) = (None, None);
            for _ in 0..2 {
                let mut connection = server.next_connection().await;
                let first = connection.next_received().await;
                if method(&first) == USER_DATA_SUBSCRIBE {
                    let status = connection.next_received().await;
                    assert_eq!(method(&status), SESSION_STATUS);
                    user = Some(connection);
                } else {
                    market = Some(connection);
                }
            }
            let market = market.unwrap();
            if let Some(first) = first {
                market.send(Command::Send(first));
            }
            (server, market, user.unwrap())
        })
    });
    let queue = LiveQueue::start(
        venue(url.clone(), url, rest),
        Market::Binance {
            symbol: "BTCUSDT".to_string(),
            watchdog,
        },
        user,
        observed,
        None,
        liveness,
    );
    let (server, market, user) = binance.join().unwrap();
    let binance = Binance {
        _slot: slot,
        _runtime: runtime,
        server,
        market,
        user,
    };
    (queue, binance)
}

/// Empty candles are skipped, a gap is only logged, and every event carries the candle's own
/// time; an invalid message comes out at the time of the last candle.
#[test]
fn candles_come_out_at_their_own_time() {
    let (mut queue, binance) = started(Observed::default(), None);
    for message in [
        trade_at(1),
        candle_at(2),
        trade_at(3),
        trade_at(5),
        "nope".to_string(),
    ] {
        binance.market.send(Command::Send(message));
    }
    let mut candle = |at: i64| {
        let event = queue.next_event().expect("an event");
        assert_eq!(event.ts(), at);
        let Kind::MarketData(candle) = event.kind() else {
            panic!("expected a candle, got {event:?}")
        };
        assert_eq!(candle.timestamp().as_nanosecond(), i128::from(at));
        assert_eq!(candle.volume().to_string(), "0.5");
    };
    candle(T0 + SEC);
    candle(T0 + 3 * SEC);
    candle(T0 + 5 * SEC);

    let event = queue.next_event().expect("an event");
    assert_eq!(event.ts(), T0 + 5 * SEC);
    let Kind::FeedError(error) = event.kind() else {
        panic!("expected a feed error, got {event:?}")
    };
    assert!(
        error
            .to_string()
            .starts_with(r#"invalid message "nope": invalid JSON: "#),
        "{error}"
    );
}

#[test]
fn losing_the_feed_before_the_start_fails_it() {
    log_lines::listen_everywhere();
    let _slot = Slot::take();
    let url = Runtime::new().unwrap().block_on(unreachable_url());
    let started = LiveQueue::start(
        venue(url.clone(), url, None),
        Market::Binance {
            symbol: "BTCUSDT".to_string(),
            watchdog: WATCHDOG,
        },
        PATIENT,
        Observed::default(),
        None,
        silent_after_a_second(Duration::from_secs(1)),
    );
    let Err(error) = started else {
        panic!("started without market data")
    };
    let error = error.to_string();
    assert!(
        error.starts_with("before the start: no sign of life for 1.")
            && error.ends_with("s into the halt"),
        "{error}"
    );
}

/// The user data stream gone after the start, and refused from then on: the queue stops, and
/// says why.
#[test]
fn losing_the_user_data_stream_stops_the_queue() {
    let hasty = user_feed::Watchdog {
        give_up: Duration::from_secs(1),
        down_after: Duration::from_secs(1),
        ..PATIENT
    };
    let (queue, binance) = start_watched(
        Some(candle_at(0)),
        Observed::default(),
        None,
        WATCHDOG,
        hasty,
        common::always_current(),
    );
    let mut queue = holding_nothing(queue.unwrap());
    binance.server.refuse_subscriptions(usize::MAX);
    binance.user.send(Command::Drop);
    assert!(queue.next_event().is_none());
    let why = queue.stopped().unwrap();
    assert!(
        why.starts_with("user data stream lost: not subscribed for "),
        "{why}"
    );
}

/// Both streams subscribe, no candle comes: no start.
#[test]
fn the_start_waits_for_a_candle() {
    let (started, _binance) = start_watched(
        None,
        Observed::default(),
        None,
        WATCHDOG,
        PATIENT,
        silent_after_a_second(Duration::from_secs(1)),
    );
    let Err(error) = started else {
        panic!("started without a candle")
    };
    let error = error.to_string();
    assert!(
        error.starts_with("before the start: no sign of life for 1.")
            && error.ends_with("s into the halt"),
        "{error}"
    );
}

/// Candles come, the user data stream never subscribes: no start.
#[test]
fn the_start_waits_for_the_user_data_stream() {
    log_lines::listen_everywhere();
    let _slot = Slot::take();
    let runtime = Runtime::new().unwrap();
    let mut server = runtime.block_on(Server::start());
    let market = server.url.clone();
    let nowhere = runtime.block_on(unreachable_url());
    let handle = runtime.handle().clone();
    let candles = std::thread::spawn(move || {
        handle.block_on(async move {
            let mut connection = server.next_connection().await;
            connection.assert_subscribed().await;
            connection.send(Command::Send(candle_at(0)));
            connection.send(Command::Send(trade_at(1)));
            (server, connection)
        })
    });
    let hasty = user_feed::Watchdog {
        give_up: Duration::from_secs(1),
        ..PATIENT
    };
    let started = LiveQueue::start(
        venue(market, nowhere, None),
        Market::Binance {
            symbol: "BTCUSDT".to_string(),
            watchdog: WATCHDOG,
        },
        hasty,
        Observed::default(),
        None,
        common::always_current(),
    );
    let _binance = candles.join().unwrap();
    let Err(error) = started else {
        panic!("started without the user data stream")
    };
    let error = error.to_string();
    assert!(
        error.starts_with("before the start: user data stream lost: not subscribed for "),
        "{error}"
    );
}

/// A demo buy's `NEW`, `TRADE` and the balances after it
/// (`fixtures/demo-round_trip_2-user_stream.jsonl`), for order `id`.
fn recorded_buy(id: &str) -> [String; 3] {
    let recorded = include_str!("fixtures/demo-round_trip_2-user_stream.jsonl");
    let line = |n: usize| {
        let line = recorded.lines().nth(n).unwrap();
        line.replace("01a22dc9-f8f2-71fb-80e3-78b3c7112835", id)
    };
    [line(0), line(1), line(2)]
}

/// The buy's `T`, 2026-11-30T18:49:01.045Z, in ns: after every [`candle_at`] time.
const BUY_T: i64 = 1_796_064_541_045_000_000;

fn method(request: &str) -> String {
    let request: serde_json::Value = serde_json::from_str(request).unwrap();
    request["method"].as_str().unwrap().to_string()
}

/// An order goes out, the stream reports it at Binance's time, and a candle older than that
/// comes out at it: the clock never goes back. The RMS gets the last price and the free BNB.
#[test]
fn reports_come_out_at_their_time_and_the_clock_never_goes_back() {
    let observed = Observed::default();
    let (mut queue, binance) = started(observed.clone(), None);
    let Binance { market, user, .. } = &binance;
    market.send(Command::Send(trade_at(1)));
    assert_eq!(queue.next_event().unwrap().ts(), T0 + SEC);

    let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
    let order = OrderBuilder::new(instruments::btc_usdt().instrument, Side::Buy, quantity)
        .verify()
        .unwrap()
        .build();
    let id = order.order_id();
    queue.submit(Request::SendOrder(order));
    for message in recorded_buy(&id.to_string()) {
        user.send(Command::Send(message));
    }
    let event = queue.next_event().unwrap();
    assert!(
        matches!(event.kind(), Kind::Exec(ExecEvent::Ack(a)) if *a == id),
        "{event:?}"
    );
    assert_eq!(event.ts(), BUY_T);
    let event = queue.next_event().unwrap();
    assert!(
        matches!(event.kind(), Kind::Exec(ExecEvent::Fill(f)) if f.order_id() == id),
        "{event:?}"
    );
    assert_eq!(event.ts(), BUY_T);
    // The balances came on the other connection: given time to arrive first.
    std::thread::sleep(A_WHILE);

    market.send(Command::Send(trade_at(2)));
    let event = queue.next_event().unwrap();
    let Kind::MarketData(candle) = event.kind() else {
        panic!("expected a candle, got {event:?}")
    };
    assert_eq!(candle.timestamp().as_nanosecond(), i128::from(T0 + 2 * SEC));
    assert_eq!(event.ts(), BUY_T);

    let btc = instruments::btc_usdt().instrument;
    assert_eq!(observed.price(&btc).unwrap().to_string(), "60760.01");
    assert_eq!(observed.bnb().unwrap().to_string(), "0");
}

/// The user data stream drops, and its first subscriptions again are refused. Meanwhile every
/// order is rejected ("the stream is down"), and answered with a new one, as the OMS does: the
/// subscription still comes through, and an order goes out.
#[test]
fn rejects_answered_with_orders_dont_keep_the_subscription_waiting() {
    let posts = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&posts);
    let rest_runtime = Runtime::new().unwrap();
    let rest = rest_runtime.block_on(Rest::start(move |request| {
        if request.method == "POST" {
            counted.fetch_add(1, Ordering::SeqCst);
        }
        Answer::Json(200, include_str!("fixtures/demo-ack.json").to_string())
    }));
    let (mut queue, binance) = started(Observed::default(), Some(rest.url.clone()));
    let Binance {
        server,
        market,
        user,
        ..
    } = binance;
    server.refuse_subscriptions(10);
    user.send(Command::Drop);

    // Candles keep coming, so the queue always has something to hand out.
    let stop = Arc::new(AtomicBool::new(false));
    let stopped = Arc::clone(&stop);
    let candles = std::thread::spawn(move || {
        for s in 1.. {
            if stopped.load(Ordering::SeqCst) {
                break;
            }
            market.send(Command::Send(trade_at(s)));
            std::thread::sleep(Duration::from_millis(50));
        }
    });
    let buy = || {
        let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
        OrderBuilder::new(instruments::btc_usdt().instrument, Side::Buy, quantity)
            .verify()
            .unwrap()
            .build()
    };
    // Orders may go out before the queue learns of the drop: the one that counts goes out after
    // a refusal.
    let deadline = Instant::now() + Duration::from_secs(10);
    let (mut pending, mut refused, mut posted) = (None, 0, 0);
    loop {
        let now_posted = posts.load(Ordering::SeqCst);
        if now_posted > posted {
            posted = now_posted;
            pending = None;
            if refused > 0 {
                break;
            }
        }
        assert!(
            Instant::now() < deadline,
            "{refused} refused, none went out after"
        );
        if pending.is_none() {
            let order = buy();
            pending = Some(order.order_id());
            queue.submit(Request::SendOrder(order));
        }
        let event = queue.next_event().unwrap();
        if let Kind::Exec(ExecEvent::Reject(id, RejectReason::Venue(why))) = event.kind() {
            assert_eq!(Some(*id), pending);
            assert_eq!(
                why,
                "the user data stream is down: nothing would follow the order"
            );
            pending = None;
            refused += 1;
        }
    }
    stop.store(true, Ordering::SeqCst);
    candles.join().unwrap();
}

/// The wall clock, ns.
fn wall() -> i64 {
    i64::try_from(jiff::Timestamp::now().as_nanosecond()).unwrap()
}

fn start_timer(queue: &mut LiveQueue, key: u32, ms: u64) {
    queue.submit(Request::StartTimer(
        Timer::Strategy(key),
        Duration::from_millis(ms),
    ));
}

/// The next event, which must be timer `key`: when it came out, and its time.
fn timer(queue: &mut LiveQueue, key: u32) -> (Instant, i64) {
    let event = queue.next_event().unwrap();
    assert!(
        matches!(event.kind(), Kind::Timer(Timer::Strategy(k)) if *k == key),
        "{event:?}"
    );
    (Instant::now(), event.ts())
}

/// Nothing comes from Binance: the queue wakes by itself, the timer's duration after it was
/// started, and stamps it with that time.
#[test]
fn a_timer_comes_out_with_nothing_else_coming() {
    let (mut queue, _binance) = started(Observed::default(), None);
    let (started, before) = (Instant::now(), wall());
    start_timer(&mut queue, 1, 300);
    let after = wall();

    let (out, at) = timer(&mut queue, 1);
    let waited = out - started;
    assert!(waited >= Duration::from_millis(300), "{waited:?}");
    // Before the market watchdog, after 1 s of silence, would wake the queue anyway.
    assert!(waited < Duration::from_millis(800), "{waited:?}");
    assert!(
        (before + 300_000_000..=after + 300_000_000).contains(&at),
        "{at}"
    );
}

#[test]
fn starting_a_pending_timer_again_replaces_it() {
    let (mut queue, _binance) = started(Observed::default(), None);
    let started = Instant::now();
    start_timer(&mut queue, 1, 100);
    start_timer(&mut queue, 1, 300);
    start_timer(&mut queue, 9, 600);

    let (out, _) = timer(&mut queue, 1);
    assert!(out - started >= Duration::from_millis(300));
    // Not again at 100 ms: the next one is the last.
    timer(&mut queue, 9);
}

#[test]
fn timers_come_out_in_the_order_they_come_due() {
    let (mut queue, _binance) = started(Observed::default(), None);
    start_timer(&mut queue, 1, 400);
    start_timer(&mut queue, 2, 200);

    let (_, first) = timer(&mut queue, 2);
    let (_, then) = timer(&mut queue, 1);
    assert!(then > first);
}

/// Candles that arrive while a timer is pending come out as they arrive; the timer comes out at
/// its time, and the clock never goes back.
#[test]
fn candles_come_out_while_a_timer_is_pending() {
    let (mut queue, binance) = started(Observed::default(), None);
    let started = Instant::now();
    start_timer(&mut queue, 1, 500);
    binance.market.send(Command::Send(trade_at(1)));
    binance.market.send(Command::Send(trade_at(2)));

    for at in [T0 + SEC, T0 + 2 * SEC] {
        let event = queue.next_event().unwrap();
        assert!(matches!(event.kind(), Kind::MarketData(_)), "{event:?}");
        assert_eq!(event.ts(), at);
    }
    assert!(started.elapsed() < Duration::from_millis(500));
    let (out, at) = timer(&mut queue, 1);
    assert!(out - started >= Duration::from_millis(500));

    // A candle older than the timer comes out at the timer's time.
    binance.market.send(Command::Send(trade_at(3)));
    let event = queue.next_event().unwrap();
    assert!(matches!(event.kind(), Kind::MarketData(_)), "{event:?}");
    assert_eq!(event.ts(), at);
}

/// Counts the orders placed on Binance; answers each with an ack.
fn counting_rest() -> (Runtime, Rest, Arc<AtomicUsize>) {
    let posts = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&posts);
    let runtime = Runtime::new().unwrap();
    let rest = runtime.block_on(Rest::start(move |request| {
        if request.method == "POST" {
            counted.fetch_add(1, Ordering::SeqCst);
        }
        Answer::Json(200, include_str!("fixtures/demo-ack.json").to_string())
    }));
    (runtime, rest, posts)
}

fn buy(queue: &mut LiveQueue) -> oms::OrderId {
    let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
    let order = OrderBuilder::new(instruments::btc_usdt().instrument, Side::Buy, quantity)
        .verify()
        .unwrap()
        .build();
    let id = order.order_id();
    queue.submit(Request::SendOrder(order));
    id
}

fn next_kind(queue: &mut LiveQueue) -> (i64, String) {
    let event = queue.next_event().unwrap();
    let kind = match event.kind() {
        Kind::MarketData(_) => "candle".to_string(),
        Kind::Exec(ExecEvent::Ack(_)) => "ack".to_string(),
        Kind::Exec(ExecEvent::Fill(fill)) => format!("fill @ {}", fill.price()),
        Kind::Held(_, position) => format!("Binance holds {position}"),
        other => format!("{other:?}"),
    };
    (event.ts(), kind)
}

/// Candles days old: an order goes to the simulator, as in a backtest. It's acked 150 ms
/// after it was sent and fills at the next candle's open; Binance never sees it.
#[test]
fn behind_orders_go_to_the_simulator() {
    let (_runtime, rest, posts) = counting_rest();
    let (mut queue, binance) = started_behind(Some(rest.url.clone()));
    binance.market.send(Command::Send(trade_at(1)));
    assert_eq!(next_kind(&mut queue), (T0 + SEC, "candle".to_string()));
    buy(&mut queue);
    assert_eq!(
        next_kind(&mut queue),
        (T0 + SEC + 150_000_000, "ack".to_string())
    );
    binance.market.send(Command::Send(trade_at(2)));
    assert_eq!(next_kind(&mut queue), (T0 + 2 * SEC, "candle".to_string()));
    assert_eq!(
        next_kind(&mut queue),
        (T0 + 2 * SEC + 150_000_000, "fill @ 60760.01".to_string())
    );
    std::thread::sleep(A_WHILE);
    assert_eq!(posts.load(Ordering::SeqCst), 0);
}

/// A current candle comes while the simulator still owes a fill: orders go to Binance only
/// after it, and then Binance holds what it really holds, nothing; the next order goes there.
#[test]
fn orders_go_to_binance_once_the_simulator_owes_nothing() {
    let (_runtime, rest, posts) = counting_rest();
    let (mut queue, binance) = started_behind(Some(rest.url.clone()));
    binance.market.send(Command::Send(trade_at(1)));
    next_kind(&mut queue);
    buy(&mut queue);
    assert_eq!(next_kind(&mut queue).1, "ack");

    let lines = log_lines::with_targets(|| {
        binance.market.send(Command::Send(current_trade()));
        let kinds: Vec<String> = (0..3).map(|_| next_kind(&mut queue).1).collect();
        assert_eq!(kinds, ["candle", "fill @ 60760.01", "Binance holds 0"]);
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("orders go")).collect();
    assert_eq!(ours, ["INFO notification: current: orders go to Binance"]);
    assert_eq!(posts.load(Ordering::SeqCst), 0);
    buy(&mut queue);
    let deadline = Instant::now() + SOON;
    while posts.load(Ordering::SeqCst) == 0 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert_eq!(posts.load(Ordering::SeqCst), 1);
}

/// On Binance, the queue reads the next candle 3.5 s after it closed, later than 2 s: behind,
/// an error, and the next order goes to the simulator. Pings keep the connection meanwhile.
#[test]
fn falling_behind_sends_orders_to_the_simulator_again() {
    let (_runtime, rest, posts) = counting_rest();
    let limits = Limits {
        current_within: Duration::from_secs(2),
        behind_after: Duration::from_secs(2),
        ..TESTNET
    };
    let (mut queue, binance) = started_judging(Some(rest.url.clone()), limits);
    let second = just_closed();
    binance.market.send(Command::Send(trade_at(second)));
    assert_eq!(next_kind(&mut queue).1, "Binance holds 0");
    assert_eq!(next_kind(&mut queue).1, "candle");

    binance.market.send(Command::Send(trade_at(second + 1)));
    for _ in 0..7 {
        std::thread::sleep(Duration::from_millis(500));
        binance.market.send(Command::Ping);
    }
    let lines = log_lines::with_targets(|| {
        assert_eq!(next_kind(&mut queue).1, "candle");
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("orders go")).collect();
    assert_eq!(
        ours,
        ["ERROR binance_example::live: behind: orders go to the simulator"]
    );
    buy(&mut queue);
    assert_eq!(next_kind(&mut queue).1, "ack");
    std::thread::sleep(A_WHILE);
    assert_eq!(posts.load(Ordering::SeqCst), 0);
}

/// What Binance holds is what our fills there add up to: a buy filled on Binance, then behind,
/// then current again, and Binance holds the buy.
#[test]
fn binance_holds_what_our_fills_there_add_up_to() {
    let (_runtime, rest, _posts) = counting_rest();
    let limits = Limits {
        current_within: Duration::from_secs(2),
        behind_after: Duration::from_secs(2),
        ..TESTNET
    };
    let (mut queue, binance) = started_judging(Some(rest.url.clone()), limits);
    let second = just_closed();
    binance.market.send(Command::Send(trade_at(second)));
    assert_eq!(next_kind(&mut queue).1, "Binance holds 0");
    assert_eq!(next_kind(&mut queue).1, "candle");
    let id = buy(&mut queue);
    for message in recorded_buy(&id.to_string()) {
        binance.user.send(Command::Send(message));
    }
    assert_eq!(next_kind(&mut queue).1, "ack");
    assert_eq!(next_kind(&mut queue).1, "fill @ 58430.87");

    binance.market.send(Command::Send(trade_at(second + 1)));
    for _ in 0..7 {
        std::thread::sleep(Duration::from_millis(500));
        binance.market.send(Command::Ping);
    }
    assert_eq!(next_kind(&mut queue).1, "candle");
    binance.market.send(Command::Send(current_trade()));
    assert_eq!(next_kind(&mut queue).1, "Binance holds 0.0001");
}

/// Simulated, a timer counts from the last event's time, not the wall clock: it comes due at
/// once, at that time plus its duration.
#[test]
fn a_timer_started_while_simulating_counts_from_the_last_event() {
    let (mut queue, binance) = started_behind(None);
    binance.market.send(Command::Send(trade_at(1)));
    next_kind(&mut queue);
    let started = Instant::now();
    start_timer(&mut queue, 1, 500);
    let (out, at) = timer(&mut queue, 1);
    assert!(
        out - started < Duration::from_millis(300),
        "{:?}",
        out - started
    );
    assert_eq!(at, T0 + SEC + 500_000_000);
}

/// Never replaces a connection within a test: silence is [`Liveness`]'s to judge.
const STEADY: Watchdog = Watchdog {
    silence: Duration::from_secs(5),
    ..WATCHDOG
};

/// Every candle current; silent after 1 s, and given up `give_up_after` into the halt.
fn silent_after_a_second(give_up_after: Duration) -> Liveness<Defaults> {
    let limits = Limits {
        current_within: Duration::MAX,
        behind_after: Duration::MAX,
        silent_after: Duration::from_secs(1),
        give_up_after,
    };
    Liveness::new(Defaults, limits, jiff::Timestamp::now())
}

/// A second without a candle halts: the RMS refuses orders. The next candle ends the halt, and
/// Binance's holdings come again before it. Silence is checked once a second, so the halt
/// comes 1–2 s into it: the candle comes at 2.5 s.
#[test]
fn silence_halts_and_the_next_candle_ends_the_halt() {
    let observed = Observed::default();
    let (queue, binance) = start_watched(
        Some(candle_at(0)),
        observed.clone(),
        None,
        STEADY,
        PATIENT,
        silent_after_a_second(Duration::from_secs(60)),
    );
    let mut queue = holding_nothing(queue.unwrap());
    let lines = log_lines::with_targets(|| {
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(Duration::from_millis(2500));
                binance.market.send(Command::Send(trade_at(1)));
            });
            assert_eq!(next_kind(&mut queue).1, "Binance holds 0");
            assert_eq!(next_kind(&mut queue).1, "candle");
        });
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("halt")).collect();
    assert_eq!(
        ours,
        [
            "ERROR binance_example::live: halted: no sign of life from market data, orders refused; orders in flight looked up: 0",
            "INFO notification: halt over: orders go out again",
        ]
    );
    assert!(!observed.halted());
}

/// Binance's ping is a sign of life: halted, a ping ends the halt with what was done before it,
/// orders to Binance, and Binance's holdings come again.
#[test]
fn a_ping_ends_the_halt() {
    let observed = Observed::default();
    let (queue, binance) = start_watched(
        Some(candle_at(0)),
        observed.clone(),
        None,
        STEADY,
        PATIENT,
        silent_after_a_second(Duration::from_secs(60)),
    );
    let mut queue = holding_nothing(queue.unwrap());
    let lines = log_lines::with_targets(|| {
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(Duration::from_millis(2500));
                binance.market.send(Command::Ping);
            });
            assert_eq!(next_kind(&mut queue).1, "Binance holds 0");
        });
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("halt")).collect();
    assert_eq!(
        ours,
        [
            "ERROR binance_example::live: halted: no sign of life from market data, orders refused; orders in flight looked up: 0",
            "INFO notification: halt over: orders go out again",
        ]
    );
    assert!(!observed.halted());
}

/// Still silent a second into the halt: the queue stops, and says why. The halt isn't over:
/// no order goes out.
#[test]
fn silence_into_the_halt_stops_the_run() {
    let (queue, _binance) = start_watched(
        Some(candle_at(0)),
        Observed::default(),
        None,
        STEADY,
        PATIENT,
        silent_after_a_second(Duration::from_secs(1)),
    );
    let mut queue = holding_nothing(queue.unwrap());
    let lines = log_lines::with_targets(|| {
        assert!(queue.next_event().is_none());
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("halt")).collect();
    assert_eq!(
        ours,
        [
            "ERROR binance_example::live: halted: no sign of life from market data, orders refused; orders in flight looked up: 0"
        ]
    );
    let why = queue.stopped().unwrap();
    assert!(
        why.starts_with("no sign of life for 1.") && why.ends_with("s into the halt"),
        "{why}"
    );
}

/// Halted with an order in flight: it is looked up, and the lookup fails, so the queue stops.
#[test]
fn a_failed_lookup_while_halted_stops_the_run() {
    let runtime = Runtime::new().unwrap();
    let rest = runtime.block_on(Rest::start(|request| match request.method.as_str() {
        "POST" => Answer::Json(200, include_str!("fixtures/demo-ack.json").to_string()),
        _ => Answer::Json(200, "not json".to_string()),
    }));
    let (queue, _binance) = start_watched(
        Some(candle_at(0)),
        Observed::default(),
        Some(rest.url.clone()),
        STEADY,
        PATIENT,
        silent_after_a_second(Duration::from_secs(8)),
    );
    let mut queue = holding_nothing(queue.unwrap());
    let id = buy(&mut queue);
    let lines = log_lines::with_targets(|| {
        assert!(queue.next_event().is_none());
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("halt")).collect();
    assert_eq!(
        ours,
        [
            "ERROR binance_example::live: halted: no sign of life from market data, orders refused; orders in flight looked up: 1"
        ]
    );
    let why = queue.stopped().unwrap();
    let expected = format!("halted, and our orders' state is unknown: lookup of {id} failed: ");
    assert!(why.starts_with(&expected), "{why}");
}

/// The queue on a recording, with the user data stream on a fake Binance.
struct OnRecording {
    _slot: Slot,
    _runtime: Runtime,
    _server: Server,
    _user: Connection,
    _temp: Temp,
    path: std::path::PathBuf,
}

impl OnRecording {
    /// A line as `record` writes it.
    fn message(payload: &str) -> String {
        format!("1795657567024000000\tmessage\t{payload}\n")
    }

    fn append(&self, payload: &str) {
        use std::io::Write;
        let mut file = std::fs::OpenOptions::new()
            .append(true)
            .open(&self.path)
            .unwrap();
        file.write_all(Self::message(payload).as_bytes()).unwrap();
    }
}

/// Starts the queue on a recording holding what `payloads` makes (once the test's turn has
/// come, so a current candle is still current), candles judged as Binance's 1-second ones are,
/// REST from `rest`. Nothing new for 10 s stops it, so a test waiting for what never
/// comes fails instead of hanging.
fn start_on_recording(
    test: &str,
    payloads: impl FnOnce() -> Vec<String>,
    rest: Option<String>,
) -> (LiveQueue, OnRecording) {
    log_lines::listen_everywhere();
    let slot = Slot::take();
    let temp = Temp::new(test);
    let path = temp.file("demo-BTCUSDT-kline_1s-1795657565.tsv");
    let lines: String = payloads().iter().map(|p| OnRecording::message(p)).collect();
    std::fs::write(&path, lines).unwrap();
    let runtime = Runtime::new().unwrap();
    let mut server = runtime.block_on(Server::start());
    let url = server.url.clone();
    let nowhere = runtime.block_on(unreachable_url());
    let handle = runtime.handle().clone();
    let binance = std::thread::spawn(move || {
        handle.block_on(async move {
            let mut user = server.next_connection().await;
            assert_eq!(method(&user.next_received().await), USER_DATA_SUBSCRIBE);
            assert_eq!(method(&user.next_received().await), SESSION_STATUS);
            (server, user)
        })
    });
    let impatient = Limits {
        silent_after: Duration::from_secs(5),
        give_up_after: Duration::from_secs(5),
        ..TESTNET
    };
    let queue = LiveQueue::start(
        venue(nowhere, url, rest),
        Market::Recording(path.clone()),
        PATIENT,
        Observed::default(),
        None,
        Liveness::new(Defaults, impatient, jiff::Timestamp::now()),
    )
    .unwrap();
    let (server, user) = binance.join().unwrap();
    let recording = OnRecording {
        _slot: slot,
        _runtime: runtime,
        _server: server,
        _user: user,
        _temp: temp,
        path,
    };
    (queue, recording)
}

/// A recording read at once: its candles days old, orders go to the simulator, and what it
/// answers comes out in time order among the candles already read: the ack 150 ms after the
/// order, before the next candle; the fill 150 ms after that candle's open, before the one after.
#[test]
fn a_recording_is_simulated_in_time_order() {
    let (_runtime, rest, posts) = counting_rest();
    let payloads = || vec![candle_at(0), trade_at(1), trade_at(2), trade_at(3)];
    let (mut queue, _recording) =
        start_on_recording("on-recording-order", payloads, Some(rest.url.clone()));
    assert_eq!(next_kind(&mut queue), (T0 + SEC, "candle".to_string()));
    buy(&mut queue);
    let kinds: Vec<(i64, String)> = (0..4).map(|_| next_kind(&mut queue)).collect();
    assert_eq!(
        kinds,
        [
            (T0 + SEC + 150_000_000, "ack".to_string()),
            (T0 + 2 * SEC, "candle".to_string()),
            (T0 + 2 * SEC + 150_000_000, "fill @ 60760.01".to_string()),
            (T0 + 3 * SEC, "candle".to_string()),
        ]
    );
    std::thread::sleep(A_WHILE);
    assert_eq!(posts.load(Ordering::SeqCst), 0);
}

/// Past the end of what the recording held, a candle written to it just after it closed is
/// current: Binance's holdings come first, and the next order goes to Binance.
#[test]
fn a_current_candle_written_to_the_recording_switches_to_binance() {
    let (_runtime, rest, posts) = counting_rest();
    let payloads = || vec![candle_at(0), trade_at(1), trade_at(2)];
    let (mut queue, recording) =
        start_on_recording("on-recording-switch", payloads, Some(rest.url.clone()));
    assert_eq!(next_kind(&mut queue).1, "candle");
    assert_eq!(next_kind(&mut queue).1, "candle");

    recording.append(&current_trade());
    assert_eq!(next_kind(&mut queue).1, "Binance holds 0");
    assert_eq!(next_kind(&mut queue).1, "candle");
    buy(&mut queue);
    let deadline = Instant::now() + SOON;
    while posts.load(Ordering::SeqCst) == 0 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(10));
    }
    assert_eq!(posts.load(Ordering::SeqCst), 1);
}

/// A current candle already in the recording at the start, after older ones: orders go to the
/// simulator until the strategy has had every candle before it and the simulator owes nothing;
/// then Binance's holdings come, then the current candle.
#[test]
fn a_current_candle_waits_for_the_candles_before_it() {
    let (_runtime, rest, posts) = counting_rest();
    let payloads = || vec![candle_at(0), trade_at(1), trade_at(2), current_trade()];
    let (mut queue, _recording) =
        start_on_recording("on-recording-before", payloads, Some(rest.url.clone()));
    assert_eq!(next_kind(&mut queue), (T0 + SEC, "candle".to_string()));
    buy(&mut queue);
    let kinds: Vec<String> = (0..5).map(|_| next_kind(&mut queue).1).collect();
    assert_eq!(
        kinds,
        [
            "ack",
            "candle",
            "fill @ 60760.01",
            "Binance holds 0",
            "candle"
        ]
    );
    std::thread::sleep(A_WHILE);
    assert_eq!(posts.load(Ordering::SeqCst), 0);
}
