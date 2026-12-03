//! The live queue over the real feed and a local fake server.

mod common;

use std::time::Duration;

use binance_example::feed::Watchdog;
use binance_example::instruments;
use binance_example::live::{LiveQueue, Venue};
use binance_example::rms::Observed;
use binance_example::user_feed;
use binance_sdk::config::{
    ConfigurationRestApi, ConfigurationWebsocketApi, ConfigurationWebsocketStreams,
};
use binance_sdk::spot::{SpotRestApi, SpotWsApi, SpotWsStreams};
use common::{
    A_WHILE, Command, Connection, SESSION_STATUS, Server, USER_DATA_SUBSCRIBE, candle_at, trade_at,
    unreachable_url,
};
use engine::event::{EventSource, Kind};
use mdata::{HasTimestamp, HasVolume};
use oms::order::OrderBuilder;
use oms::protocol::{ExecEvent, Request, RequestSink};
use tokio::runtime::Runtime;
use tradeprim::Side;
use tradeprim::position::NonZeroQuantity;

/// Gives up within seconds, so a queue that never hands anything out fails instead of hanging.
const WATCHDOG: Watchdog = Watchdog {
    silence: Duration::from_secs(1),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(3),
};

/// Never gives up within a test.
const PATIENT: user_feed::Watchdog = user_feed::Watchdog {
    check_every: Duration::from_secs(60),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(600),
};

/// 2026-11-26T01:46:05Z, [`candle_at`]'s zero, in ns.
const T0: i64 = 1_795_657_565_000_000_000;
const SEC: i64 = 1_000_000_000;

/// Market data from `url`; the user data stream and REST go nowhere, and the user feed doesn't
/// give up within a test.
fn venue(url: String) -> Venue {
    let nowhere = Runtime::new().unwrap().block_on(unreachable_url());
    venue_with_user(url, nowhere)
}

/// Market data from `market`, the user data stream from `user`; REST goes nowhere, so an
/// order's answer says nothing.
fn venue_with_user(market: String, user: String) -> Venue {
    let streams = ConfigurationWebsocketStreams::builder()
        .ws_url(market)
        .reconnect_delay(100)
        .build()
        .unwrap();
    let nowhere = Runtime::new().unwrap().block_on(unreachable_url());
    let api = ConfigurationWebsocketApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .ws_url(user)
        .build()
        .unwrap();
    let client = ConfigurationRestApi::builder()
        .api_key("key".to_string())
        .api_secret("secret".to_string())
        .base_path(nowhere.replace("ws://", "http://"))
        .build()
        .unwrap();
    Venue {
        streams: SpotWsStreams::from_config(streams),
        api: SpotWsApi::from_config(api),
        client: SpotRestApi::from_config(client),
        resolve_at: binance_example::executor::RESOLVE_AT.to_vec(),
    }
}

fn start(venue: Venue) -> LiveQueue {
    LiveQueue::start(
        venue,
        "BTCUSDT".to_string(),
        WATCHDOG,
        PATIENT,
        Observed::default(),
        None,
    )
    .unwrap()
}

/// Empty candles are skipped, a gap is only logged, and every event carries the candle's own
/// time; an invalid message comes out at the time of the last candle.
#[test]
fn candles_come_out_at_their_own_time() {
    let server_runtime = Runtime::new().unwrap();
    let mut server = server_runtime.block_on(Server::start());
    let mut queue = start(venue(server.url.clone()));
    let mut connection = server_runtime.block_on(server.next_connection());
    server_runtime.block_on(connection.assert_subscribed());

    for message in [
        candle_at(0),
        trade_at(1),
        candle_at(2),
        trade_at(3),
        trade_at(5),
        "nope".to_string(),
    ] {
        connection.send(Command::Send(message));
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
#[should_panic(expected = "market data lost: no candle for ")]
fn losing_the_feed_panics() {
    let url = Runtime::new().unwrap().block_on(unreachable_url());
    let mut queue = start(venue(url));
    queue.next_event();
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
    let server_runtime = Runtime::new().unwrap();
    let mut server = server_runtime.block_on(Server::start());
    let observed = Observed::default();
    let mut queue = LiveQueue::start(
        venue_with_user(server.url.clone(), server.url.clone()),
        "BTCUSDT".to_string(),
        WATCHDOG,
        PATIENT,
        observed.clone(),
        None,
    )
    .unwrap();
    let (mut market, mut user): (Option<Connection>, Option<Connection>) = (None, None);
    for _ in 0..2 {
        let mut connection = server_runtime.block_on(server.next_connection());
        let first = server_runtime.block_on(connection.next_received());
        if method(&first) == USER_DATA_SUBSCRIBE {
            let status = server_runtime.block_on(connection.next_received());
            assert_eq!(method(&status), SESSION_STATUS);
            user = Some(connection);
        } else {
            market = Some(connection);
        }
    }
    let (market, user) = (market.unwrap(), user.unwrap());
    // The status check answered: subscribed by the time the feed has sent it on.
    std::thread::sleep(A_WHILE);

    market.send(Command::Send(candle_at(0)));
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
