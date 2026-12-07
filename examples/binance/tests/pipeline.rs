//! A live run's whole pipeline: a scripted strategy, the OMS, `BinanceRms` and the live queue
//! with its executor, against local fake servers that play back what demo sent.
//!
//! Each test pins the run's trace: what the strategy saw, what was sent, and every warning and
//! error, at the engine's clock, plus what our own code logs on the engine thread. The servers
//! go step by step, each step waiting until the trace shows the last one was taken in: the two
//! streams come on different connections, and only that keeps their messages in order.

mod common;

use std::fmt::Debug;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use binance_example::feed;
use binance_example::instruments::{self, ExchangeInfo, Listed};
use binance_example::journal::Journal;
use binance_example::live::{LiveQueue, Venue};
use binance_example::rms::{BinanceRms, Observed};
use binance_example::strategies::cycle::{Config, Cycle};
use binance_example::user_feed;
use binance_sdk::config::{
    ConfigurationRestApi, ConfigurationWebsocketApi, ConfigurationWebsocketStreams,
};
use binance_sdk::spot::{SpotRestApi, SpotWsApi, SpotWsStreams};
use common::rest::{Answer, HttpRequest, Rest};
use common::{CANDLE, Command, Connection, SOON, Server, Temp, USER_DATA_SUBSCRIBE};
use engine::event::{Event, EventSource, Kind};
use engine::event_loop::run;
use engine::strategy::{Timers, Traded};
use engine::telemetry::SimClock;
use foldhash::HashMap;
use instrid::instruments::Instrument;
use jiff::Timestamp;
use mdata::{Ohlcv, Tagged};
use oms::desired::Desired;
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::protocol::{ExecEvent, RejectReason, Request, RequestSink, Timer};
use oms::rms::NaiveRms;
use tokio::runtime::Runtime;
use tokio::sync::mpsc::{UnboundedReceiver, UnboundedSender, unbounded_channel};
use tokio::time::timeout;
use tracing::field::{Field, Visit};
use tracing::{Level, Subscriber};
use tracing_subscriber::Layer;
use tracing_subscriber::layer::{Context, SubscriberExt};
use tradeprim::position::Position;
use tradeprim::quantity::Quantity;

type Record = Tagged<Ohlcv>;

/// Patient within a test, but a test whose servers stop sending fails within seconds.
const MARKET: feed::Watchdog = feed::Watchdog {
    silence: Duration::from_secs(3),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(6),
    down_after: Duration::from_secs(6),
};

const USER: user_feed::Watchdog = user_feed::Watchdog {
    check_every: Duration::from_secs(60),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(600),
    down_after: Duration::from_secs(600),
};

/// An order whose placing got no answer is looked up this long after the answer.
const LOOKUPS: [Duration; 2] = [Duration::from_millis(200), Duration::from_millis(400)];

/// Demo, with BNB to pay the fees: a BTCUSDT buy and sell (lines 3-8), then BNB sold and bought
/// by hand with `market_order` (lines 9-14).
const BNB_RUN: &str = include_str!("fixtures/demo-bnb-user_stream.jsonl");
/// The free BNB before the buy (line 2), as the startup check reads it.
const BNB_FREE: &str = "0.01998500";
const BNB_MIN: &str = "0.01";

/// A demo buy whose placing timed out: what the stream said, and what lookups found.
const TIMED_OUT: &str = include_str!("fixtures/demo-unknown-user_stream.jsonl");
const TIMED_OUT_ORDERS: &str = include_str!("fixtures/demo-unknown-orders.json");
const TIMED_OUT_TRADES: &str = include_str!("fixtures/demo-unknown-trades.json");

const ACK: &str = include_str!("fixtures/demo-ack.json");
const ACK_ID: &str = "01a22fb7-25b7-719e-9100-d245106973db";
const INSUFFICIENT_BALANCE: &str = include_str!("fixtures/demo-insufficient_balance.json");

const ORDER: &str = "/api/v3/order";
const TRADES: &str = "/api/v3/myTrades";

/// The log target of the lines the strategy and the queue write for the trace.
const TRACE: &str = "trace";

/// A buy and a sell, each filled at Binance's time, and flat in the end.
#[test]
fn a_round_trip() {
    let trace = run_pipeline(
        scripted(&["0.0001", "0", "0"]),
        Some(BNB_FREE),
        None,
        ack,
        async |binance| {
            binance.candle(1_796_081_833_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 3..=5, &id));
            binance.until("free BNB: 0.01997694").await;

            binance.candle(1_796_081_835_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 6..=8, &id));
            binance.until("free BNB: 0.01996888").await;

            binance.candle(1_796_081_836_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "23:37:13.000  candle, held 0, want 0.0001",
            "23:37:13.000  send Market Buy 0.0001",
            "23:37:14.141  ack",
            "23:37:14.141  fill Buy 0.0001 @ 59719.71, held 0.0001",
            "23:37:14.141  DEBUG free BNB: 0.01997694",
            "23:37:15.000  candle, held 0.0001, want 0",
            "23:37:15.000  send Market Sell 0.0001",
            "23:37:15.072  ack",
            "23:37:15.072  fill Sell 0.0001 @ 59719.7, held 0",
            "23:37:15.072  DEBUG free BNB: 0.01996888",
            "23:37:16.000  candle, held 0, want 0",
        ]
    );
}

/// Binance turns an order down; the OMS makes a new one once the wait after it, 1 s, is over.
#[test]
fn an_order_binance_refuses() {
    let posts = AtomicUsize::new(0);
    let answer = move |request: &HttpRequest| match posts.fetch_add(1, Ordering::SeqCst) {
        0 => Answer::Json(400, INSUFFICIENT_BALANCE.to_string()),
        _ => ack(request),
    };
    let script = &["0.0001", "0.0001"];
    let trace = run_pipeline(
        scripted(script),
        Some(BNB_FREE),
        None,
        answer,
        async |binance| {
            binance.candle(1_796_081_832_000);
            binance.order().await;
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 3..=5, &id));
            binance.until("free BNB: 0.01997694").await;

            binance.candle(1_796_081_835_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "23:37:12.000  candle, held 0, want 0.0001",
            "23:37:12.000  send Market Buy 0.0001",
            "23:37:12.000  WARN reject",
            "23:37:12.000  WARN no new order for 1s",
            r#"23:37:12.000  reject: Bad request: Account has insufficient balance for requested action.: {"code":-2010,"msg":"Account has insufficient balance for requested action."}"#,
            "23:37:12.000  StartTimer(Backoff, 1s)",
            "(wall clock)  send Market Buy 0.0001",
            "(wall clock)  ack",
            "(wall clock)  fill Buy 0.0001 @ 59719.71, held 0.0001",
            "(wall clock)  DEBUG free BNB: 0.01997694",
            "(wall clock)  candle, held 0.0001, want 0.0001",
        ]
    );
}

/// The placing times out, but the order went through: the stream reports it, and the lookup
/// finds it over and adds nothing.
#[test]
fn an_order_that_timed_out_and_was_filled() {
    let answer = |request: &HttpRequest| match (request.method.as_str(), request.path.as_str()) {
        ("POST", ORDER) => Answer::Silent,
        _ => looked_up(request),
    };
    let trace = run_pipeline(
        scripted(&["0.0001", "0.0001"]),
        Some(BNB_FREE),
        None,
        answer,
        async |binance| {
            binance.candle(1_796_090_675_000);
            let id = binance.order().await;
            binance.until("placed or not").await;
            binance.stream(replay(TIMED_OUT, 0..=2, &id));
            binance.until("free BNB").await;
            binance.until("looked up after").await;

            binance.candle(1_796_090_677_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "02:04:35.000  candle, held 0, want 0.0001",
            "02:04:35.000  send Market Buy 0.0001",
            "02:04:35.000  ERROR placed or not: looking it up",
            "02:04:36.300  ack",
            "02:04:36.300  fill Buy 0.0001 @ 59578.01, held 0.0001",
            "02:04:36.300  DEBUG free BNB: 0.02893759",
            "02:04:36.300  DEBUG looked up after the stream ended it: nothing new",
            "02:04:37.000  candle, held 0.0001, want 0.0001",
        ]
    );
}

/// The user data stream drops after the order's NEW: its trade comes from the lookup that
/// follows the new subscription.
#[test]
fn the_stream_drops_mid_order() {
    let answer = |request: &HttpRequest| match (request.method.as_str(), request.path.as_str()) {
        ("POST", ORDER) => ack(request),
        _ => looked_up(request),
    };
    let trace = run_pipeline(
        scripted(&["0.0001", "0.0001"]),
        Some(BNB_FREE),
        None,
        answer,
        async |binance| {
            binance.candle(1_796_090_675_000);
            let id = binance.order().await;
            binance.stream(replay(TIMED_OUT, 0..=0, &id));
            binance.until("ack").await;
            binance.user.send(Command::Drop);
            // Kept, or the server closes it.
            binance.user = binance.server.next_connection().await;
            binance.until("fill").await;

            binance.candle(1_796_090_677_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "02:04:35.000  candle, held 0, want 0.0001",
            "02:04:35.000  send Market Buy 0.0001",
            "02:04:36.300  ack",
            "02:04:36.300  WARN user data stream reconnecting, orders refused meanwhile",
            "02:04:36.300  INFO subscribed again, looking up the orders in flight",
            "02:04:36.300  ack",
            "02:04:36.300  fill Buy 0.0001 @ 59578.01, held 0.0001",
            "02:04:37.000  candle, held 0.0001, want 0.0001",
        ]
    );
}

/// BNB sold by hand drops below the minimum: buys are refused until it's bought back.
#[test]
fn buys_stop_while_bnb_is_low() {
    let script = &["0.0001", "0", "0.0001", "0.0001"];
    let trace = run_pipeline(
        scripted(script),
        Some(BNB_FREE),
        None,
        ack,
        async |binance| {
            binance.candle(1_796_081_833_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 3..=5, &id));
            binance.until("free BNB: 0.01997694").await;

            binance.candle(1_796_081_835_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 6..=8, &id));
            binance.until("free BNB: 0.01996888").await;

            binance.stream(lines(BNB_RUN, 9..=11));
            binance.until("free BNB: 0.00896063").await;
            binance.candle(1_796_081_841_000);
            binance.until("orders refused").await;

            binance.stream(lines(BNB_RUN, 12..=14));
            binance.until("free BNB: 0.02894563").await;
            // The run ends with this candle: its order may never leave.
            binance.candle(1_796_081_846_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "23:37:13.000  candle, held 0, want 0.0001",
            "23:37:13.000  send Market Buy 0.0001",
            "23:37:14.141  ack",
            "23:37:14.141  fill Buy 0.0001 @ 59719.71, held 0.0001",
            "23:37:14.141  DEBUG free BNB: 0.01997694",
            "23:37:15.000  candle, held 0.0001, want 0",
            "23:37:15.000  send Market Sell 0.0001",
            "23:37:15.072  ack",
            "23:37:15.072  fill Sell 0.0001 @ 59719.7, held 0",
            "23:37:15.072  DEBUG free BNB: 0.01996888",
            "23:37:15.072  WARN an event of an order not in flight",
            "23:37:15.072  WARN a trade of an order not in flight",
            "23:37:15.072  DEBUG free BNB: 0.00896063",
            "23:37:21.000  candle, held 0, want 0.0001",
            "23:37:21.000  ERROR orders refused: BNB below the minimum, a buy's fee would come out of what it buys",
            "23:37:21.000  WARN an event of an order not in flight",
            "23:37:21.000  WARN a trade of an order not in flight",
            "23:37:21.000  DEBUG free BNB: 0.02894563",
            "23:37:26.000  candle, held 0, want 0.0001",
            "23:37:26.000  INFO orders approved again",
            "23:37:26.000  send Market Buy 0.0001",
        ]
    );
}

/// A wish between two steps is rounded down, a short one kept at zero.
#[test]
fn what_binance_rms_lets_through() {
    let script = &["0.000105", "-0.0001", "0"];
    let trace = run_pipeline(
        scripted(script),
        Some(BNB_FREE),
        None,
        ack,
        async |binance| {
            binance.candle(1_796_081_833_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 3..=5, &id));
            binance.until("free BNB: 0.01997694").await;

            binance.candle(1_796_081_835_000);
            let id = binance.order().await;
            binance.stream(replay(BNB_RUN, 6..=8, &id));
            binance.until("free BNB: 0.01996888").await;

            binance.candle(1_796_081_836_000);
        },
    );
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "23:37:13.000  candle, held 0, want 0.000105",
            "23:37:13.000  send Market Buy 0.0001",
            "23:37:14.141  ack",
            "23:37:14.141  fill Buy 0.0001 @ 59719.71, held 0.0001",
            "23:37:14.141  DEBUG free BNB: 0.01997694",
            "23:37:15.000  candle, held 0.0001, want -0.0001",
            "23:37:15.000  WARN short wanted on spot, kept at zero",
            "23:37:15.000  send Market Sell 0.0001",
            "23:37:15.072  ack",
            "23:37:15.072  fill Sell 0.0001 @ 59719.7, held 0",
            "23:37:15.072  DEBUG free BNB: 0.01996888",
            "23:37:16.000  candle, held 0, want 0",
            "23:37:16.000  INFO no longer wants short",
        ]
    );
}

/// `Cycle` holds for half a second from the first candle, then is flat for as long, once; it
/// ends the run on the timer that ends the last phase.
#[test]
fn the_cycle_strategy() {
    let config = Config {
        instrument: btc(),
        quantity: Quantity::from_str_unchecked("0.0001").non_zero().unwrap(),
        cycles: 1,
        phase: Duration::from_millis(500),
    };
    let cycle = move || Cycle::new(config);
    let trace = run_pipeline(cycle, Some(BNB_FREE), None, ack, async |binance| {
        binance.candle(1_796_081_833_000);
        let id = binance.order().await;
        binance.stream(replay(BNB_RUN, 3..=5, &id));
        binance.until("free BNB: 0.01997694").await;

        let id = binance.order().await;
        binance.stream(replay(BNB_RUN, 6..=8, &id));
        binance.until("free BNB: 0.01996888").await;
    });
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0",
            "23:37:13.000  candle, held 0, want 0.0001",
            "23:37:13.000  StartTimer(Strategy(0), 500ms)",
            "23:37:13.000  send Market Buy 0.0001",
            "23:37:14.141  ack",
            "23:37:14.141  fill Buy 0.0001 @ 59719.71, held 0.0001",
            "23:37:14.141  DEBUG free BNB: 0.01997694",
            "(wall clock)  timer Strategy(0), held 0.0001, want 0",
            "(wall clock)  StartTimer(Strategy(0), 500ms)",
            "(wall clock)  send Market Sell 0.0001",
            "(wall clock)  ack",
            "(wall clock)  fill Sell 0.0001 @ 59719.7, held 0",
            "(wall clock)  DEBUG free BNB: 0.01996888",
            "(wall clock)  timer Strategy(0), held 0, want 0",
        ]
    );
}

/// Restarted while holding: the journal says so, so nothing is bought again, and the hold ends
/// on its timer. Then the journal holds nothing.
#[test]
fn the_cycle_strategy_restarted_while_holding() {
    let temp = Temp::new("restarted");
    let path = temp.file("demo-cycle.json");
    std::fs::write(
        &path,
        r#"{"held": {"BTCUSDT": {"position": "0.0001", "order": "01a22ed1-d591-7147-86de-0d010f5e620e",
           "price": "59719.71", "at": "2026-11-30T23:37:14.141Z"}}, "sent": []}"#,
    )
    .unwrap();
    let config = Config {
        instrument: btc(),
        quantity: Quantity::from_str_unchecked("0.0001").non_zero().unwrap(),
        cycles: 1,
        phase: Duration::from_millis(500),
    };
    let cycle = move || Cycle::new(config);
    let journal = Journal::open(&path).unwrap();
    let trace = run_pipeline(cycle, Some(BNB_FREE), Some(journal), ack, async |binance| {
        binance.candle(1_796_081_833_000);
        let id = binance.order().await;
        binance.stream(replay(BNB_RUN, 6..=8, &id));
        binance.until("free BNB: 0.01996888").await;
    });
    assert_eq!(
        trace,
        [
            "00:00:00.000  INFO user data stream subscribed, orders go out",
            "00:00:00.000  INFO current: orders go to Binance",
            "00:00:00.000  Binance holds 0.0001",
            "23:37:13.000  candle, held 0.0001, want 0.0001",
            "23:37:13.000  StartTimer(Strategy(0), 500ms)",
            "(wall clock)  timer Strategy(0), held 0.0001, want 0",
            "(wall clock)  StartTimer(Strategy(0), 500ms)",
            "(wall clock)  send Market Sell 0.0001",
            "(wall clock)  ack",
            "(wall clock)  fill Sell 0.0001 @ 59719.7, held 0",
            "(wall clock)  DEBUG free BNB: 0.01996888",
            "(wall clock)  timer Strategy(0), held 0, want 0",
        ]
    );
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        "{\n  \"held\": {},\n  \"sent\": []\n}"
    );
}

/// Runs the pipeline over the strategy `strategy` makes, until it is done.
/// REST answers with `answer`; `scenario` plays Binance's streams. With `bnb_free`, fees are
/// charged: the startup check found that much free BNB. With a `journal`, the run starts holding
/// what it says, and keeps it.
fn run_pipeline<S: Traded<Record> + 'static>(
    strategy: impl FnOnce() -> S + Send + 'static,
    bnb_free: Option<&'static str>,
    journal: Option<Journal>,
    answer: impl Fn(&HttpRequest) -> Answer + Send + Sync + 'static,
    scenario: impl AsyncFnOnce(&mut Binance),
) -> Vec<String> {
    let runtime = Runtime::new().unwrap();
    let server = runtime.block_on(Server::start());
    let rest = runtime.block_on(Rest::start(answer));
    let venue = venue(&server.url, &rest.url);
    let (lines_tx, lines) = unbounded_channel();
    let engine = std::thread::spawn(move || traced(venue, strategy, bnb_free, journal, lines_tx));
    // Kept until the engine is done: dropping it closes the streams.
    let _binance = runtime.block_on(async {
        let mut binance = Binance::connect(server, rest, lines).await;
        binance.until("user data stream subscribed").await;
        scenario(&mut binance).await;
        binance
    });
    engine.join().unwrap()
}

/// Both streams from `ws`, REST from `rest`: as the trading client, with a short timeout.
fn venue(ws: &str, rest: &str) -> Venue {
    let streams = ConfigurationWebsocketStreams::builder()
        .ws_url(ws.to_string())
        .reconnect_delay(100)
        .build()
        .unwrap();
    let api = ConfigurationWebsocketApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .ws_url(ws.to_string())
        .build()
        .unwrap();
    let client = ConfigurationRestApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .base_path(rest.to_string())
        .timeout(300)
        .retries(0)
        .build()
        .unwrap();
    Venue {
        streams: SpotWsStreams::from_config(streams),
        api: SpotWsApi::from_config(api),
        client: SpotRestApi::from_config(client),
        resolve_at: LOOKUPS.to_vec(),
    }
}

/// BTCUSDT as live lists it.
fn listed() -> Vec<Listed> {
    let info: ExchangeInfo =
        serde_json::from_str(include_str!("fixtures/live-exchange_info.json")).unwrap();
    instruments::from_exchange_info(&info, &[instruments::btc_usdt()]).unwrap()
}

fn btc() -> Instrument {
    instruments::btc_usdt().instrument
}

/// Runs the engine on this thread, and returns its trace; each line also goes to `lines`.
fn traced<S: Traded<Record>>(
    venue: Venue,
    strategy: impl FnOnce() -> S,
    bnb_free: Option<&str>,
    journal: Option<Journal>,
    lines: UnboundedSender<String>,
) -> Vec<String> {
    let listed = listed();
    let observed = Observed::default();
    let bnb_min = bnb_free.map(|free| {
        observed.set_bnb(Quantity::from_str_unchecked(free));
        Quantity::from_str_unchecked(BNB_MIN)
    });
    let rms = BinanceRms::new(NaiveRms, listed, observed.clone(), bnb_min);
    let trace = Trace::default();
    let clock = SimClock::new();
    let capture = Capture {
        trace: Arc::clone(&trace),
        lines,
        clock: clock.clone(),
        began: i64::try_from(Timestamp::now().as_nanosecond()).unwrap(),
    };
    let subscriber = tracing_subscriber::registry().with(capture);
    tracing::subscriber::with_default(subscriber, || {
        let mut pf = Portfolio::new();
        for fill in journal.iter().flat_map(Journal::held) {
            pf.push_fill(fill);
        }
        let live = LiveQueue::start(
            venue,
            "BTCUSDT".to_string(),
            MARKET,
            USER,
            observed,
            journal,
            common::always_current(),
        )
        .unwrap();
        let mut queue = Recorder { inner: live };
        let mut strategy = Logged { inner: strategy() };
        run(&mut queue, &mut strategy, Oms::default(), pf, &rms, &clock);
    });
    std::mem::take(&mut *trace.lock().unwrap())
}

/// Binance's side: the two stream connections and REST.
struct Binance {
    market: Connection,
    user: Connection,
    server: Server,
    rest: Rest,
    trace: UnboundedReceiver<String>,
    /// The trace so far, for a test that fails.
    seen: Vec<String>,
    /// When the last candle sent opened, in ms.
    last_candle: Option<i64>,
}

impl Binance {
    /// Takes the market and the user data connections, in whichever order they come.
    async fn connect(mut server: Server, rest: Rest, trace: UnboundedReceiver<String>) -> Self {
        let (mut market, mut user) = (None, None);
        for _ in 0..2 {
            let mut connection = server.next_connection().await;
            let first: serde_json::Value =
                serde_json::from_str(&connection.next_received().await).unwrap();
            if first["method"] == USER_DATA_SUBSCRIBE {
                user = Some(connection);
            } else {
                market = Some(connection);
            }
        }
        Self {
            market: market.unwrap(),
            user: user.unwrap(),
            server,
            rest,
            trace,
            seen: Vec::new(),
            last_candle: None,
        }
    }

    /// The 1-second BTCUSDT candle opening at `open` (ms), with trades; before it, an empty one
    /// for each second since the last, as Binance sends them.
    fn candle(&mut self, open: i64) {
        let empty = self.last_candle.map_or(open, |last| last + 1000);
        for at in (empty..open).step_by(1000) {
            self.market.send(Command::Send(kline(at, "0.00000000")));
        }
        self.market.send(Command::Send(kline(open, "0.50000000")));
        self.last_candle = Some(open);
    }

    fn stream(&self, messages: Vec<String>) {
        for message in messages {
            self.user.send(Command::Send(message));
        }
    }

    /// The client id of the next order placed.
    async fn order(&mut self) -> String {
        let Ok(posted) = timeout(SOON, self.rest.next("POST", ORDER)).await else {
            self.fail("no order");
        };
        posted.query["newClientOrderId"].clone()
    }

    /// Panics with the trace so far.
    fn fail(&mut self, why: &str) -> ! {
        while let Ok(line) = self.trace.try_recv() {
            self.seen.push(line);
        }
        panic!("{why} after {:#?}", self.seen)
    }

    /// Waits for the next trace line that contains `part`.
    async fn until(&mut self, part: &str) {
        loop {
            let Some(line) = timeout(SOON, self.trace.recv()).await.ok().flatten() else {
                self.fail(&format!("no line with {part:?}"));
            };
            self.seen.push(line);
            if self.seen.last().is_some_and(|line| line.contains(part)) {
                return;
            }
        }
    }
}

/// [`CANDLE`] opening at `open` (ms), with volume `volume`.
fn kline(open: i64, volume: &str) -> String {
    CANDLE
        .replace(
            r#""t":1795657565000,"T":1795657565999"#,
            &format!(r#""t":{open},"T":{}"#, open + 999),
        )
        .replace(r#""v":"0.00000000""#, &format!(r#""v":"{volume}""#))
}

/// Lines `range` of a recording, as recorded.
fn lines(recording: &str, range: std::ops::RangeInclusive<usize>) -> Vec<String> {
    let (skip, take) = (*range.start(), range.end() - range.start() + 1);
    recording
        .lines()
        .skip(skip)
        .take(take)
        .map(str::to_string)
        .collect()
}

/// Lines `range` of a recording, their order's client id replaced by `id`.
fn replay(recording: &str, range: std::ops::RangeInclusive<usize>, id: &str) -> Vec<String> {
    lines(recording, range)
        .into_iter()
        .map(|line| {
            let message: serde_json::Value = serde_json::from_str(&line).unwrap();
            match message["event"]["c"].as_str() {
                Some(recorded) => line.replace(recorded, id),
                None => line,
            }
        })
        .collect()
}

/// The demo ACK, for the order asked for.
fn ack(request: &HttpRequest) -> Answer {
    let id = &request.query["newClientOrderId"];
    Answer::Json(200, ACK.replace(ACK_ID, id))
}

/// The timed-out order, filled, for the order asked about.
fn looked_up(request: &HttpRequest) -> Answer {
    match (request.method.as_str(), request.path.as_str()) {
        ("GET", ORDER) => {
            let mut orders: serde_json::Value = serde_json::from_str(TIMED_OUT_ORDERS).unwrap();
            let mut order = orders[0].take();
            order["clientOrderId"] = request.query["origClientOrderId"].clone().into();
            Answer::Json(200, order.to_string())
        }
        ("GET", TRADES) => Answer::Json(200, TIMED_OUT_TRADES.to_string()),
        (method, path) => panic!("unexpected {method} {path}"),
    }
}

/// A signed quantity as a position: `-` is short.
fn position(quantity: &str) -> Position {
    let (short, lots) = match quantity.strip_prefix('-') {
        Some(lots) => (true, lots),
        None => (false, quantity),
    };
    match Quantity::from_str_unchecked(lots).non_zero() {
        None => Position::Flat,
        Some(lots) if short => Position::Short(lots),
        Some(lots) => Position::Long(lots),
    }
}

/// The live queue, logging each request that reaches it.
struct Recorder {
    inner: LiveQueue,
}

impl RequestSink for Recorder {
    fn submit(&mut self, request: Request) {
        let what = match &request {
            Request::SendOrder(order) => format!(
                "send {:?} {:?} {}",
                order.order_type(),
                order.side(),
                order.quantity().qty()
            ),
            Request::StartTimer(Timer::Backoff(_), wait) => {
                format!("StartTimer(Backoff, {wait:?})")
            }
            other => format!("{other:?}"),
        };
        tracing::info!(target: TRACE, "{what}");
        self.inner.submit(request);
    }
}

impl EventSource for Recorder {
    type Record = Record;

    fn next_event(&mut self) -> Option<Event<Record>> {
        self.inner.next_event()
    }
}

/// A strategy that wants `script[i]` BTCUSDT from the `i`-th candle on, and is done after the
/// last.
fn scripted(script: &'static [&'static str]) -> impl FnOnce() -> Scripted + Send {
    move || Scripted {
        script,
        seen: 0,
        desired: HashMap::default(),
    }
}

struct Scripted {
    script: &'static [&'static str],
    /// Candles seen so far.
    seen: usize,
    desired: HashMap<Instrument, Desired>,
}

impl Traded<Record> for Scripted {
    fn on_event(&mut self, event: &Event<Record>, _pf: &Portfolio, _timers: &mut Timers) {
        let Kind::MarketData(_) = event.kind() else {
            return;
        };
        let mut desired = Desired::new();
        desired.set_desired_position(position(self.script[self.seen]));
        self.desired.insert(btc(), desired);
        self.seen += 1;
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn done(&self) -> bool {
        self.seen == self.script.len()
    }
}

/// Logs every event `inner` sees for the trace, with the position it wants after a candle.
struct Logged<S> {
    inner: S,
}

impl<S: Traded<Record>> Traded<Record> for Logged<S> {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio, timers: &mut Timers) {
        self.inner.on_event(event, pf, timers);
        let held = pf.position(&btc());
        let want = self
            .inner
            .desired()
            .get(&btc())
            .map_or(Position::Flat, |d| *d.dp());
        let what = match event.kind() {
            Kind::MarketData(_) => format!("candle, held {held}, want {want}"),
            Kind::Exec(ExecEvent::Ack(_)) => "ack".to_string(),
            Kind::Exec(ExecEvent::Fill(fill)) => format!(
                "fill {:?} {} @ {}, held {held}",
                fill.side(),
                fill.quantity().qty(),
                fill.price()
            ),
            Kind::Exec(ExecEvent::Reject(_, RejectReason::Venue(why))) => format!("reject: {why}"),
            Kind::Exec(ExecEvent::Expired(..)) => "expired".to_string(),
            Kind::FeedError(error) => format!("feed error: {error}"),
            Kind::Timer(timer) => format!("timer {timer:?}, held {held}, want {want}"),
            Kind::Held(..) => format!("Binance holds {held}"),
            other => format!("{other:?}"),
        };
        tracing::info!(target: TRACE, "{what}");
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        self.inner.desired()
    }

    fn done(&self) -> bool {
        self.inner.done()
    }
}

type Trace = Arc<Mutex<Vec<String>>>;

/// Fills the trace at the engine's clock: every line with target `trace`, every warning and
/// error, and whatever our own code logs (on this thread: the bridge's threads have no
/// subscriber). A time from the wall clock, as a timer's, differs on every run: it shows as
/// `(wall clock)`, and so does every later one, which the clock never goes back from.
struct Capture {
    trace: Trace,
    lines: UnboundedSender<String>,
    clock: SimClock,
    /// The wall clock when the run began, ns: no time from a recording is this late.
    began: i64,
}

impl<S: Subscriber> Layer<S> for Capture {
    fn on_event(&self, event: &tracing::Event<'_>, _ctx: Context<'_, S>) {
        let meta = event.metadata();
        let level = *meta.level();
        let mut message = Message::default();
        event.record(&mut message);
        let ours = meta
            .module_path()
            .is_some_and(|path| path.starts_with("binance_example"));
        let line = if meta.target() == TRACE {
            message.0
        // In `tracing`, less verbose is smaller: ERROR < WARN < INFO.
        } else if level <= Level::WARN || ours {
            format!("{level} {}", message.0)
        } else {
            return;
        };
        let now = self.clock.get();
        let now = if now >= self.began {
            "(wall clock)".to_string()
        } else {
            Timestamp::from_nanosecond(now.into())
                .expect("i64 nanoseconds are in range")
                .strftime("%H:%M:%S%.3f")
                .to_string()
        };
        let line = format!("{now}  {line}");
        let _ = self.lines.send(line.clone());
        self.trace.lock().unwrap().push(line);
    }
}

/// The `message` field of a log line, without the other fields.
#[derive(Default)]
struct Message(String);

impl Visit for Message {
    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        if field.name() == "message" {
            self.0 = format!("{value:?}");
        }
    }
}
