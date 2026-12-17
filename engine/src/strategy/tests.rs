use std::{
    fmt,
    sync::{Arc, Mutex},
};

use foldhash::HashMap;
use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use jiff::Timestamp;
use oms::{
    OrderId,
    desired::Desired,
    fill::Fill,
    holding::Holding,
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Timer},
};
use tradeprim::{Side, currency::Currency, position::Position, price::Price, quantity::Quantity};

use tracing::{
    Subscriber,
    field::{Field, Visit},
};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};

use super::{Live, Switched, Timers, Traded};
use crate::event::{Event, Kind};

fn spy() -> Instrument {
    Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).expect("valid asset"),
        Asset::new("USD", AssetClass::Currency).expect("valid asset"),
        Mic::arcx(),
        Currency::usd().into(),
    ))
}

fn id() -> OrderId {
    "01a22ed1-d591-7147-86de-0d010f5e620e".parse().unwrap()
}

#[derive(Debug)]
struct Broken;

impl fmt::Display for Broken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("broken")
    }
}

impl std::error::Error for Broken {}

/// One event of every kind a strategy hears, `Held` last.
fn every_kind() -> Vec<Kind<u8>> {
    let two = Quantity::from_str_unchecked("2").non_zero().unwrap();
    let price = Price::from_str_unchecked("500");
    let fill = Fill::new(id(), Timestamp::UNIX_EPOCH, spy(), Side::Buy, two, price);
    vec![
        Kind::MarketData(7),
        Kind::Exec(ExecEvent::Ack(id())),
        Kind::Exec(ExecEvent::Fill(fill)),
        Kind::Exec(ExecEvent::Reject(id(), RejectReason::DuplicateOrderId)),
        Kind::Exec(ExecEvent::CancelResponse(id(), true)),
        Kind::Exec(ExecEvent::Expired(spy(), id())),
        Kind::FeedError(Box::new(Broken)),
        Kind::Timer(Timer::Strategy(3)),
        Kind::Timer(Timer::Backoff(spy())),
        Kind::MarketClosed(spy()),
        Kind::MarketOpen(spy()),
        Kind::Held(spy(), Holding::new(Position::Long(two), price)),
    ]
}

fn hear<S: Traded<u8>>(strategy: &mut S, kinds: Vec<Kind<u8>>) {
    let pf = Portfolio::new();
    for kind in kinds {
        strategy.on_event(&Event::new(0, kind), &pf, &mut Timers::default());
    }
}

/// Writes down every handler it is called through.
#[derive(Default)]
struct Heard {
    desired: HashMap<Instrument, Desired>,
    heard: Vec<String>,
}

impl Traded<u8> for Heard {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn on_market_data(&mut self, md: &u8, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push(format!("market data {md}"));
    }

    fn on_fill(&mut self, fill: &Fill, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push(format!("fill at {}", fill.price()));
    }

    fn on_ack(&mut self, _order_id: &OrderId, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push("ack".to_owned());
    }

    fn on_reject(
        &mut self,
        _order_id: &OrderId,
        reject_reason: &RejectReason,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        self.heard.push(format!("reject {reject_reason}"));
    }

    fn on_cancel_response(
        &mut self,
        _order_id: &OrderId,
        success: bool,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        self.heard.push(format!("cancel response {success}"));
    }

    fn on_expired(
        &mut self,
        _instrument: &Instrument,
        _order_id: &OrderId,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        self.heard.push("expired".to_owned());
    }

    fn on_feed_error(
        &mut self,
        err: &(dyn std::error::Error + Send),
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        self.heard.push(format!("feed error {err}"));
    }

    fn on_market_closed(&mut self, instrument: &Instrument, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push(format!("{instrument} closed"));
    }

    fn on_market_open(&mut self, instrument: &Instrument, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push(format!("{instrument} open"));
    }

    fn on_timer(&mut self, key: u32, _pf: &Portfolio, _timers: &mut Timers) {
        self.heard.push(format!("timer {key}"));
    }
}

impl Switched<u8> for Heard {
    fn on_held(
        &mut self,
        _instrument: Instrument,
        holding: Holding,
        _pf: &Portfolio,
        _timers: &mut Timers,
    ) {
        self.heard.push(format!("held {holding}"));
    }
}

/// Every event but `Held`.
fn not_held() -> Vec<Kind<u8>> {
    let mut kinds = every_kind();
    kinds.pop();
    kinds
}

#[test]
fn each_event_reaches_its_own_handler_and_the_oms_timers_none() {
    let mut strategy = Heard::default();
    hear(&mut strategy, not_held());
    assert_eq!(
        strategy.heard,
        [
            "market data 7",
            "ack",
            "fill at 500",
            "reject duplicate order id",
            "cancel response true",
            "expired",
            "feed error broken",
            "timer 3",
            "Stock:Equity|SPY/Currency|USD@ARCX(USD) closed",
            "Stock:Equity|SPY/Currency|USD@ARCX(USD) open",
        ]
    );
}

#[test]
fn run_live_held_reaches_on_held_and_the_rest_on_event() {
    let mut strategy = Live::new(Heard::default());
    hear(&mut strategy, every_kind());
    assert_eq!(
        strategy.inner().heard,
        [
            "market data 7",
            "ack",
            "fill at 500",
            "reject duplicate order id",
            "cancel response true",
            "expired",
            "feed error broken",
            "timer 3",
            "Stock:Equity|SPY/Currency|USD@ARCX(USD) closed",
            "Stock:Equity|SPY/Currency|USD@ARCX(USD) open",
            "held 2 at 500",
        ]
    );
}

#[test]
#[should_panic(expected = "the venue holds 2 at 500 of")]
fn held_is_refused_by_a_strategy_not_run_live() {
    hear(&mut Heard::default(), every_kind());
}

/// Writes only what a strategy must.
#[derive(Default)]
struct Bare {
    desired: HashMap<Instrument, Desired>,
}

impl Traded<u8> for Bare {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}

#[test]
fn the_defaults_take_every_event_but_a_timer_and_held() {
    let mut kinds = not_held();
    kinds.retain(|kind| !matches!(kind, Kind::Timer(Timer::Strategy(_))));
    hear(&mut Bare::default(), kinds);
}

#[test]
#[should_panic(expected = "timer 3 came due, but the strategy has no `on_timer`")]
fn a_timer_needs_on_timer() {
    hear(&mut Bare::default(), vec![Kind::Timer(Timer::Strategy(3))]);
}

/// Takes every event in one place.
#[derive(Default)]
struct Whole {
    desired: HashMap<Instrument, Desired>,
    events: usize,
}

impl Traded<u8> for Whole {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn on_event(&mut self, _event: &Event<u8>, _pf: &Portfolio, _timers: &mut Timers) {
        self.events += 1;
    }
}

#[test]
fn a_strategy_writing_on_event_gets_every_event_there() {
    let mut strategy = Whole::default();
    hear(&mut strategy, every_kind());
    assert_eq!(strategy.events, 12);
}

/// The lines logged while `f` runs, as `LEVEL message field=value ...`.
fn logged(f: impl FnOnce()) -> Vec<String> {
    let lines = Lines::default();
    let subscriber = tracing_subscriber::registry().with(lines.clone());
    tracing::subscriber::with_default(subscriber, f);
    lines.0.lock().unwrap().clone()
}

#[derive(Clone, Default)]
struct Lines(Arc<Mutex<Vec<String>>>);

impl<S: Subscriber> Layer<S> for Lines {
    fn on_event(&self, event: &tracing::Event<'_>, _ctx: Context<'_, S>) {
        let mut line = Line::default();
        event.record(&mut line);
        let level = event.metadata().level();
        self.0
            .lock()
            .unwrap()
            .push(format!("{level} {}{}", line.message, line.fields));
    }
}

#[derive(Default)]
struct Line {
    message: String,
    fields: String,
}

impl Visit for Line {
    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        if field.name() == "message" {
            self.message = format!("{value:?}");
        } else {
            self.fields += &format!(" {}={value:?}", field.name());
        }
    }
}

#[test]
fn the_defaults_log_these_lines() {
    let mut kinds = not_held();
    kinds.retain(|kind| !matches!(kind, Kind::Timer(Timer::Strategy(_))));
    let mut wanting_spy = Bare::default();
    wanting_spy.desired.insert(spy(), Desired::new());
    let lines = logged(|| {
        hear(&mut Bare::default(), kinds);
        hear(
            &mut wanting_spy,
            vec![Kind::Exec(ExecEvent::Expired(spy(), id()))],
        );
    });
    let id = "OrderId(01a22ed1-d591-7147-86de-0d010f5e620e)";
    let usd = r#"Currency(CurrencyTag { alphabetic_code: "USD", precision: 2 })"#;
    let spy = format!(
        r#"Stock(Stock {{ base: Equity("SPY"), price_quotation: {usd}, mic: ARCX, settlement: {usd} }})"#
    );
    assert_eq!(
        lines,
        [
            format!("INFO Ack order_id={id}"),
            format!(
                "INFO Fill fill=Fill {{ order_id: {id}, timestamp: 1970-01-01T00:00:00Z, \
                 instrument: {spy}, side: Buy, quantity: NonZeroQuantity {{ qty: Quantity {{ \
                 value: 2000000000 }} }}, price: Price {{ value: 500000000000 }} }}"
            ),
            format!("INFO Reject order_id={id} reject_reason=DuplicateOrderId"),
            format!("INFO CancelResponse order_id={id} success=true"),
            format!("INFO UnknownInstrumentOrderExpired instrument={spy} order_id={id}"),
            "ERROR FeedError feed_error=Broken".to_owned(),
            format!("INFO Expired instrument={spy} order_id={id}"),
        ]
    );
}
