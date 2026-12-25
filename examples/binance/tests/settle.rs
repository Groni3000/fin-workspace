//! Settling an order a run left behind, and restoring a journal a crash left, against a fake
//! REST server answering as demo did.

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use binance_example::instruments;
use binance_example::journal::{Journal, Settled, Unsettled, settle};
use binance_sdk::config::ConfigurationRestApi;
use binance_sdk::spot::SpotRestApi;
use binance_sdk::spot::rest_api::RestApi;
use common::Temp;
use common::rest::{Answer, HttpRequest, Rest};
use jiff::{SignedDuration, Timestamp};
use tokio::runtime::Runtime;

/// The demo buy whose placing timed out, as `getOrder` and `myTrades` gave it.
const ORDERS: &str = include_str!("fixtures/demo-unknown-orders.json");
const TRADES: &str = include_str!("fixtures/demo-unknown-trades.json");
const NO_SUCH_ORDER: &str = include_str!("fixtures/demo-no_such_order.json");
/// That buy's client id.
const ID: &str = "01a22f58-c115-77b5-8605-a9e1b6adf435";

const ORDER: &str = "/api/v3/order";
const MY_TRADES: &str = "/api/v3/myTrades";

const WAIT_AT_MOST: Duration = Duration::from_millis(300);

fn found(request: &HttpRequest) -> Answer {
    match request.path.as_str() {
        ORDER => {
            assert_eq!(request.query["origClientOrderId"], ID);
            let orders: serde_json::Value = serde_json::from_str(ORDERS).unwrap();
            Answer::Json(200, orders[0].to_string())
        }
        MY_TRADES => Answer::Json(200, TRADES.to_string()),
        path => panic!("unexpected {path}"),
    }
}

fn not_found() -> Answer {
    Answer::Json(400, NO_SUCH_ORDER.to_string())
}

/// REST answering with `answer`, which also gets how many times the order was asked about
/// before.
struct Binance {
    runtime: Runtime,
    _rest: Rest,
    client: RestApi,
    asked: Arc<AtomicUsize>,
}

impl Binance {
    fn start(answer: impl Fn(&HttpRequest, usize) -> Answer + Send + Sync + 'static) -> Self {
        let runtime = Runtime::new().unwrap();
        let asked = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&asked);
        let rest = runtime.block_on(Rest::start(move |request| {
            let n = if request.path == ORDER {
                counter.fetch_add(1, Ordering::SeqCst)
            } else {
                counter.load(Ordering::SeqCst)
            };
            answer(request, n)
        }));
        let config = ConfigurationRestApi::builder()
            .api_key("key".to_string())
            .api_secret("secret".to_string())
            .base_path(rest.url.clone())
            .timeout(300)
            .retries(0)
            .build()
            .unwrap();
        Self {
            runtime,
            _rest: rest,
            client: SpotRestApi::from_config(config),
            asked,
        }
    }

    fn asked(&self) -> usize {
        self.asked.load(Ordering::SeqCst)
    }
}

/// Settles an order sent `ago`, against REST answering with `answer`. Also returns how many
/// times the order was asked about, and how long it took.
fn settled(
    ago: SignedDuration,
    answer: impl Fn(&HttpRequest, usize) -> Answer + Send + Sync + 'static,
) -> (Result<Settled, String>, usize, Duration) {
    let binance = Binance::start(answer);
    let order = Unsettled {
        id: ID.parse().unwrap(),
        listed: instruments::btc_usdt(),
        sent_at: Timestamp::now() - ago,
    };
    let started = Instant::now();
    let outcome = binance
        .runtime
        .block_on(settle(&binance.client, &order, WAIT_AT_MOST));
    (outcome, binance.asked(), started.elapsed())
}

fn assert_filled(outcome: Result<Settled, String>) {
    let Ok(Settled::Found(state, trades)) = outcome else {
        panic!("expected found, got {outcome:?}");
    };
    assert_eq!(state.status, "FILLED");
    assert_eq!(state.filled.to_string(), "0.0001");
    assert_eq!(trades.len(), 1);
    assert_eq!(trades[0].id, 359063366);
    assert_eq!(trades[0].fill.price().to_string(), "59578.01");
}

#[test]
fn an_order_binance_has_is_found_with_its_trades() {
    let (outcome, asked, _) = settled(SignedDuration::from_hours(1), |r, _| found(r));
    assert_filled(outcome);
    assert_eq!(asked, 1);
}

/// Long after it was sent: one answer is enough.
#[test]
fn an_order_binance_never_knew_was_never_placed() {
    let (outcome, asked, _) = settled(SignedDuration::from_hours(1), |_, _| not_found());
    assert!(matches!(outcome, Ok(Settled::NeverPlaced)), "{outcome:?}");
    assert_eq!(asked, 1);
}

/// Sent just before the run stopped: not known yet, asked again later.
#[test]
fn an_order_sent_just_now_is_asked_about_again() {
    let (outcome, asked, _) = settled(SignedDuration::ZERO, |r, n| match n {
        0 => not_found(),
        _ => found(r),
    });
    assert_filled(outcome);
    assert_eq!(asked, 2);
}

#[test]
fn an_order_sent_just_now_and_never_known_was_never_placed() {
    let (outcome, asked, took) = settled(SignedDuration::ZERO, |_, _| not_found());
    assert!(matches!(outcome, Ok(Settled::NeverPlaced)), "{outcome:?}");
    assert_eq!(asked, 2);
    assert!(took >= WAIT_AT_MOST, "decided after {took:?}");
}

/// Three tries, a second and then two apart: about 4 s.
#[test]
fn lookups_that_fail_settle_nothing() {
    let (outcome, asked, _) = settled(SignedDuration::from_hours(1), |_, _| Answer::Silent);
    // The fake server is plain HTTP: its URL stays in the text (only Binance's https URLs are cut).
    let error = outcome.unwrap_err();
    assert!(
        error.starts_with("Connector client error: HTTP request failed: error sending request")
            && error.ends_with("operation timed out"),
        "{error}"
    );
    assert_eq!(asked, 3);
}

/// The timed-out buy on record, as a crash leaves it: with `trades` of it counted in `held`.
fn left(test: &str, held: &str, trades: &str) -> (Temp, PathBuf) {
    let temp = Temp::new(test);
    let path = temp.file("demo-cycle.json");
    let journal = format!(
        r#"{{"held": {{{held}}}, "sent": [{{"id": "{ID}", "symbol": "BTCUSDT", "side": "Buy",
           "quantity": "0.0001", "sent_at": "2026-12-01T02:04:36Z", "trades": [{trades}]}}]}}"#
    );
    fs::write(&path, journal).unwrap();
    (temp, path)
}

/// The buy's trade counted.
const HELD: &str = r#""BTCUSDT": {"position": "0.0001", "order": "01a22f58-c115-77b5-8605-a9e1b6adf435",
                     "price": "59578.01", "at": "2026-12-01T02:04:36.3Z"}"#;

/// The buy's trade counted, and the buy off the record.
const COUNTED: &str = r#"{
  "held": {
    "BTCUSDT": {
      "position": "0.0001",
      "order": "01a22f58-c115-77b5-8605-a9e1b6adf435",
      "price": "59578.01",
      "at": "2026-12-01T02:04:36.3Z"
    }
  },
  "sent": []
}"#;

const NOTHING: &str = r#"{
  "held": {},
  "sent": []
}"#;

/// Restores the journal at `path` against REST answering with `answer`.
fn restored(
    path: &Path,
    answer: impl Fn(&HttpRequest, usize) -> Answer + Send + Sync + 'static,
) -> Result<Vec<(Unsettled, Settled)>, String> {
    let binance = Binance::start(answer);
    let mut journal = Journal::open(path).unwrap();
    binance
        .runtime
        .block_on(journal.restore(&binance.client, WAIT_AT_MOST))
}

/// The run stopped after the buy went out, before its trade came.
#[test]
fn a_trade_a_crash_left_uncounted_is_counted() {
    let (_temp, path) = left("uncounted", "", "");
    let settled = restored(&path, |r, _| found(r)).unwrap();
    assert_eq!(settled.len(), 1);
    assert_eq!(settled[0].0.id.to_string(), ID);
    assert!(matches!(settled[0].1, Settled::Found(..)));
    assert_eq!(fs::read_to_string(&path).unwrap(), COUNTED);
}

/// The run stopped after the trade was counted, before the order went off the record.
#[test]
fn a_trade_counted_before_a_crash_is_not_counted_again() {
    let (_temp, path) = left("counted", HELD, "359063366");
    restored(&path, |r, _| found(r)).unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), COUNTED);
}

#[test]
fn an_order_never_placed_goes_off_the_record() {
    let (_temp, path) = left("never", "", "");
    let settled = restored(&path, |_, _| not_found()).unwrap();
    assert!(matches!(settled[..], [(_, Settled::NeverPlaced)]));
    assert_eq!(fs::read_to_string(&path).unwrap(), NOTHING);
}

/// Three tries of a second and then two apart: about 4 s.
#[test]
fn a_failed_lookup_leaves_the_record_as_it_was() {
    let (_temp, path) = left("failed", HELD, "");
    let before = fs::read_to_string(&path).unwrap();
    assert!(restored(&path, |_, _| Answer::Silent).is_err());
    assert_eq!(fs::read_to_string(&path).unwrap(), before);
}
