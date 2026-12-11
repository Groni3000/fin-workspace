//! A fee not paid in BNB is logged, on recorded demo and testnet trades. In its own test binary:
//! see `log_lines`.

mod log_lines;

use binance_example::executor::{Executor, Out, Reply};
use binance_example::instruments::{self, Listed};
use binance_example::user_feed::UserEvent;
use binance_example::user_stream::parse;
use oms::order::OrderBuilder;
use oms::protocol::Request;
use tradeprim::Side;
use tradeprim::position::NonZeroQuantity;

/// The executor's log lines for one order placed and the recorded `lines` of order `recorded`
/// (its `NEW` and `TRADE`s) coming back for it.
fn logged(
    recording: &str,
    recorded: &str,
    lines: &[usize],
    listed: Listed,
    side: Side,
) -> Vec<String> {
    let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
    let order = OrderBuilder::new(listed.instrument, side, quantity)
        .verify()
        .unwrap()
        .build();
    let id = order.order_id();
    let mut executor = Executor::new();
    let mut out = Out::default();
    executor.on_user(UserEvent::Subscribed, &mut out);
    log_lines::lines(|| {
        executor.submit(0, Request::SendOrder(order), &mut out);
        executor.on_reply(0, Reply::Placed(id), &mut out);
        for &n in lines {
            let raw = recording.lines().nth(n).unwrap();
            let raw = raw.replace(recorded, &id.to_string());
            executor.on_user(
                UserEvent::Update(parse(&raw, instruments::symbols()).unwrap()),
                &mut out,
            );
        }
    })
}

const NOT_BNB: &str = "WARN a fee not paid in BNB: run with BNB fees only";

/// Demo before it held BNB: the buy paid in BTC, the sell in USDT.
#[test]
fn a_fee_in_the_base_or_the_quote_is_logged() {
    let recording = include_str!("fixtures/demo-round_trip_2-user_stream.jsonl");
    let btc = instruments::btc_usdt();
    let buy = "01a22dc9-f8f2-71fb-80e3-78b3c7112835";
    let sell = "01a22dc9-fd77-77b6-a16a-9f0d334a3553";
    assert_eq!(logged(recording, buy, &[0, 1], btc, Side::Buy), [NOT_BNB]);
    assert_eq!(logged(recording, sell, &[3, 4], btc, Side::Sell), [NOT_BNB]);
}

#[test]
fn a_fee_in_bnb_is_not_logged() {
    let recording = include_str!("fixtures/demo-bnb-user_stream.jsonl");
    let buy = "01a22ed1-d591-7147-86de-0d010f5e620e";
    let lines = logged(recording, buy, &[3, 4], instruments::btc_usdt(), Side::Buy);
    assert!(lines.is_empty(), "{lines:?}");
}

/// Testnet charges nothing: its fees are 0, in the quote.
#[test]
fn no_fee_is_not_logged() {
    let recording = include_str!("fixtures/testnet-user_stream-partial_fill.jsonl");
    let sell = "01a218d5-e90e-704f-82b3-d793d8befbaa";
    let lines = logged(
        recording,
        sell,
        &[0, 1, 2],
        instruments::btc_eur(),
        Side::Sell,
    );
    assert!(lines.is_empty(), "{lines:?}");
}
