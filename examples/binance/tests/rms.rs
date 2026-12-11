//! Binance's rules on top of an RMS, through the OMS: what it sends for a wanted position.

use binance_example::instruments::{self, Listed, from_exchange_info};
use binance_example::rms::{BinanceRms, Observed, bnb_needed};
use binance_example::user_stream::{Update, parse};
use binance_sdk::spot::rest_api::AccountCommissionResponse;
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

/// BTCUSDT last seen at 58000, and `bnb` free.
fn seen(bnb: Option<&str>) -> Observed {
    let observed = Observed::default();
    observed.set_price(
        instruments::btc_usdt().instrument,
        Price::from_str_unchecked("58000"),
    );
    if let Some(bnb) = bnb {
        observed.set_bnb(bnb.parse().unwrap());
    }
    observed
}

/// On the hand-written instruments, which have no minimum notional, and with no BNB rule.
fn binance<R>(inner: R) -> BinanceRms<R> {
    BinanceRms::new(inner, instruments::all().to_vec(), seen(None), None)
}

/// Our instruments as Binance listed them (live, 2026-12-01): a minimum notional of 5, and
/// BTCUSDT's market max 162.89177506.
fn listed_live() -> Vec<Listed> {
    let info = serde_json::from_str(include_str!("fixtures/live-exchange_info.json")).unwrap();
    from_exchange_info(&info, &instruments::all()).unwrap()
}

fn live(observed: Observed, bnb_min: Option<&str>) -> BinanceRms<NaiveRms> {
    let bnb_min = bnb_min.map(|min| min.parse().unwrap());
    BinanceRms::new(NaiveRms, listed_live(), observed, bnb_min)
}

/// A portfolio holding `held` of `listed`, bought in one fill.
fn holding(listed: Listed, held: &str) -> Portfolio {
    let mut pf = Portfolio::new();
    if held != "0" {
        let id: OrderId = "01a22dc9-f8f2-71fb-80e3-78b3c7112835".parse().unwrap();
        let fill = Fill::new(
            id,
            Timestamp::UNIX_EPOCH,
            listed.instrument,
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
    sent_on(rms, instruments::btc_usdt(), held, want)
}

fn sent_on(rms: &impl Rms, listed: Listed, held: &str, want: Position) -> Vec<String> {
    let mut desired = Desired::new();
    desired.set_desired_position(want);
    let mut wanted = HashMap::new();
    wanted.insert(listed.instrument, desired);
    let mut sink = Sent::default();
    Oms::default().reconcile(&wanted, &holding(listed, held), rms, &mut sink);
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

/// At 58000, 0.00008 BTC is worth 4.64 USDT and 0.00009 is 5.22.
#[test]
fn an_order_worth_less_than_the_minimum_notional_is_not_sent() {
    let rms = live(seen(None), None);
    assert!(sent(&rms, "0", long("0.00008")).is_empty());
    assert_eq!(sent(&rms, "0", long("0.00009")), ["Buy 0.00009"]);
}

/// The other side of the minimum: a position worth less can't be sold either.
#[test]
fn a_position_worth_less_than_the_minimum_notional_stays() {
    assert!(sent(&live(seen(None), None), "0.00008", Position::Flat).is_empty());
}

#[test]
fn nothing_is_sent_before_a_price_is_seen() {
    assert!(sent(&live(Observed::default(), None), "0", long("0.001")).is_empty());
}

#[test]
fn an_order_above_the_market_max_is_not_sent() {
    let rms = live(seen(None), None);
    assert!(sent(&rms, "0", long("162.9")).is_empty());
    assert_eq!(sent(&rms, "0", long("162.8")), ["Buy 162.8"]);
}

/// Low on BNB, a buy's fee would come out of what it buys; a sell's comes out of the quote.
#[test]
fn low_bnb_stops_buys_not_sells() {
    let low = live(seen(Some("0.0099")), Some("0.01"));
    assert!(sent(&low, "0", long("0.0001")).is_empty());
    assert_eq!(sent(&low, "0.0001", Position::Flat), ["Sell 0.0001"]);

    let enough = live(seen(Some("0.01")), Some("0.01"));
    assert_eq!(sent(&enough, "0", long("0.0001")), ["Buy 0.0001"]);
}

#[test]
fn unknown_bnb_stops_buys() {
    assert!(sent(&live(seen(None), Some("0.01")), "0", long("0.0001")).is_empty());
}

/// A real `outboundAccountPosition` from demo, which had no BNB.
#[test]
fn the_free_bnb_comes_from_the_stream() {
    let raw = r#"{"subscriptionId":0,"event":{"e":"outboundAccountPosition","E":1796064541050,"u":1796064541045,"B":[{"a":"BTC","f":"0.05005960","l":"0.00000000"},{"a":"BNB","f":"0.00000000","l":"0.00000000"},{"a":"USDT","f":"1963.22655644","l":"0.00000000"}]}}"#;
    let observed = seen(Some("1"));
    let Update::Balances(free) = parse(raw, instruments::symbols()).unwrap() else {
        panic!("not balances");
    };
    observed.on_balances(&free);
    assert_eq!(observed.bnb(), Some("0".parse().unwrap()));
    assert!(sent(&live(observed, Some("0.01")), "0", long("0.0001")).is_empty());
}

fn commissions(venue: &str) -> Vec<AccountCommissionResponse> {
    let path = format!(
        "{}/tests/fixtures/{venue}-commission.json",
        env!("CARGO_MANIFEST_DIR")
    );
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// Demo charges a fee on each symbol, paid in BNB; testnet charges none.
#[test]
fn bnb_is_needed_where_fees_are_charged() {
    assert_eq!(bnb_needed(&commissions("demo")), Ok(true));
    assert_eq!(bnb_needed(&commissions("testnet")), Ok(false));
}

#[test]
fn a_fee_not_paid_in_bnb_refuses() {
    let mut demo = commissions("demo");
    demo[1].discount.as_mut().unwrap().enabled_for_account = Some(false);
    let error = bnb_needed(&demo).unwrap_err();
    assert!(
        error.starts_with("ETHUSDT: a 0.00100000 fee is charged and not paid in BNB"),
        "{error}"
    );
}

/// Testnet's discount names no asset: a tax there would be a fee not paid in BNB.
#[test]
fn a_tax_counts_as_a_fee() {
    let mut testnet = commissions("testnet");
    testnet[0].tax_commission.as_mut().unwrap().taker = Some("0.00010000".to_string());
    let error = bnb_needed(&testnet).unwrap_err();
    assert!(
        error.starts_with("BTCUSDT: a 0.00010000 fee is charged and not paid in BNB"),
        "{error}"
    );
}

/// Recorded on demo with BNB fees on (`fixtures/demo-bnb-user_stream.jsonl`): buy 0.02 BNB, buy
/// and sell 0.0001 BTC, sell 0.011 BNB, buy 0.02 BNB. Every fee was paid in BNB; the sale took
/// free BNB below a 0.01 minimum, and buys stopped until it was bought back.
#[test]
fn bnb_from_a_demo_recording_stops_and_restarts_buys() {
    let observed = seen(None);
    let rms = live(observed.clone(), Some("0.01"));
    let (mut fees, mut buys) = (Vec::new(), Vec::new());
    for line in include_str!("fixtures/demo-bnb-user_stream.jsonl").lines() {
        match parse(line, instruments::symbols()).unwrap() {
            Update::Fill { trade, .. } => fees.push(trade.fee.asset),
            Update::Balances(free) => {
                observed.on_balances(&free);
                let bnb = observed.bnb().unwrap();
                buys.push(format!("{bnb}: {:?}", sent(&rms, "0", long("0.0001"))));
            }
            _ => {}
        }
    }
    assert_eq!(fees, ["BNB"; 5]);
    assert_eq!(
        buys,
        [
            r#"0.019985: ["Buy 0.0001"]"#,
            r#"0.01997694: ["Buy 0.0001"]"#,
            r#"0.01996888: ["Buy 0.0001"]"#,
            "0.00896063: []",
            r#"0.02894563: ["Buy 0.0001"]"#,
        ]
    );
}

/// BNB pays the fees, in BNB: a BNBUSDT fill wouldn't move the balance by its quantity
/// (`fixtures/demo-bnb-user_stream.jsonl`: 0.02 bought, 0.019985 added).
#[test]
fn bnb_is_never_traded() {
    let bnb = instruments::bnb_usdt();
    let observed = seen(Some("1"));
    observed.set_price(bnb.instrument, Price::from_str_unchecked("554.79"));
    let rms = live(observed, Some("0.01"));
    assert!(sent_on(&rms, bnb, "0", long("0.02")).is_empty());
    assert!(sent_on(&rms, bnb, "0.02", Position::Flat).is_empty());
    assert_eq!(sent(&rms, "0", long("0.0001")), ["Buy 0.0001"]);
}
