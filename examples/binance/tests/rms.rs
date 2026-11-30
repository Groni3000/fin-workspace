//! Binance's rules on top of an RMS, through the OMS: what it sends for a wanted position.

use binance_example::instruments;
use binance_example::rms::BinanceRms;
use foldhash::{HashMap, HashMapExt};
use jiff::Timestamp;
use oms::OrderId;
use oms::desired::Desired;
use oms::fill::Fill;
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::protocol::{Request, RequestSink};
use oms::rms::{MaxPositionRms, NaiveRms, Rms};
use tradeprim::Side;
use tradeprim::position::{NonZeroQuantity, Position};
use tradeprim::price::Price;

#[derive(Default)]
struct Sent(Vec<Request>);

impl RequestSink for Sent {
    fn submit(&mut self, req: Request) {
        self.0.push(req);
    }
}

fn qty(q: &str) -> NonZeroQuantity {
    NonZeroQuantity::new(q.parse().unwrap()).unwrap()
}

fn binance<R>(inner: R) -> BinanceRms<R> {
    BinanceRms::new(inner, instruments::all().to_vec())
}

/// A portfolio holding `held` BTCUSDT, bought in one fill.
fn holding(held: &str) -> Portfolio {
    let mut pf = Portfolio::new();
    if held != "0" {
        let id: OrderId = "01a22dc9-f8f2-71fb-80e3-78b3c7112835".parse().unwrap();
        let fill = Fill::new(
            id,
            Timestamp::UNIX_EPOCH,
            instruments::btc_usdt().instrument,
            Side::Buy,
            qty(held),
            Price::from_str_unchecked("58000"),
        );
        pf.push_fill(fill);
    }
    pf
}

/// The orders the OMS sends to take BTCUSDT from `held` to `want`.
fn sent(rms: &impl Rms, held: &str, want: Position) -> Vec<String> {
    let mut desired = Desired::new();
    desired.set_desired_position(want);
    let mut wanted = HashMap::new();
    wanted.insert(instruments::btc_usdt().instrument, desired);
    let mut sink = Sent::default();
    Oms::default().reconcile(&wanted, &holding(held), rms, &mut sink);
    sink.0
        .iter()
        .map(|request| match request {
            Request::SendOrder(order) => {
                format!("{:?} {}", order.side(), order.quantity().qty())
            }
            other => format!("{other:?}"),
        })
        .collect()
}

fn long(q: &str) -> Position {
    Position::Long(qty(q))
}

fn short(q: &str) -> Position {
    Position::Short(qty(q))
}

/// Selling below zero would sell coins the account holds besides our fills.
#[test]
fn a_short_wish_sells_only_what_we_bought() {
    let rms = binance(NaiveRms);
    assert_eq!(sent(&rms, "0.0003", short("0.001")), ["Sell 0.0003"]);
    assert!(sent(&rms, "0", short("0.001")).is_empty());
}

#[test]
fn a_wish_between_steps_is_rounded_toward_zero() {
    let rms = binance(NaiveRms);
    assert_eq!(sent(&rms, "0", long("0.000129")), ["Buy 0.00012"]);
    assert_eq!(sent(&rms, "0.00012", long("0.000005")), ["Sell 0.00012"]);
}

/// Unrounded, the OMS asks for the remainder on every event, and Binance turns it down: a demo
/// market buy of 0.000009 BTCUSDT got -1013 `Filter failure: LOT_SIZE`. Rounded, there is no
/// remainder.
#[test]
fn what_is_left_below_a_step_is_never_sent() {
    assert_eq!(
        sent(&NaiveRms, "0.00012", long("0.000129")),
        ["Buy 0.000009"]
    );
    assert!(sent(&binance(NaiveRms), "0.00012", long("0.000129")).is_empty());
}

#[test]
fn the_inner_rms_goes_first() {
    let rms = binance(MaxPositionRms::new(qty("0.0002")));
    assert_eq!(sent(&rms, "0", long("0.00035")), ["Buy 0.0002"]);
}
