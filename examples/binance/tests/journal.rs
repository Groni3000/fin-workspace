//! The executor keeping a journal, on a recorded demo round trip: what's on record after each
//! step, what a crash leaves, the lock, and writes that fail.

mod common;
mod log_lines;

use std::fs;
use std::path::Path;

use binance_example::account::{order_state, trade};
use binance_example::executor::{Executor, Out, Reply, ToVenue};
use binance_example::instruments;
use binance_example::journal::Journal;
use binance_example::user_feed::UserEvent;
use binance_example::user_stream::parse;
use binance_sdk::spot::rest_api::{GetOrderResponse, MyTradesResponseInner};
use common::Temp;
use oms::OrderId;
use oms::order::OrderBuilder;
use oms::protocol::{ExecEvent, RejectReason, Request};
use tradeprim::Side;
use tradeprim::position::NonZeroQuantity;

/// Demo: a buy of 0.0001 BTCUSDT (its `NEW` and `TRADE` on lines 3 and 4), then a sell of it
/// (6 and 7).
const RECORDING: &str = include_str!("fixtures/demo-bnb-user_stream.jsonl");
const BUY: &str = "01a22ed1-d591-7147-86de-0d010f5e620e";
const SELL: &str = "01a22ed1-d986-7126-8e36-ae35205b27f2";

/// The candle the orders were sent on: 23:37:13.
const NOW: i64 = 1_796_081_833_000_000_000;

fn subscribed(journal: Journal) -> (Executor, Out) {
    let mut executor = Executor::with_journal(journal);
    let mut out = Out::default();
    executor.on_user(UserEvent::Subscribed, &mut out);
    (executor, out)
}

/// Sends a market order for 0.0001 BTCUSDT.
fn send(executor: &mut Executor, out: &mut Out, side: Side) -> OrderId {
    let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
    let order = OrderBuilder::new(instruments::btc_usdt().instrument, side, quantity)
        .verify()
        .unwrap()
        .build();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), out);
    id
}

/// Binance's `lines` of order `recorded`, as if of order `id`.
fn stream(executor: &mut Executor, out: &mut Out, recorded: &str, id: OrderId, lines: &[usize]) {
    for &n in lines {
        let raw = RECORDING.lines().nth(n).unwrap();
        let raw = raw.replace(recorded, &id.to_string());
        executor.on_user(
            UserEvent::Update(parse(&raw, instruments::symbols()).unwrap()),
            out,
        );
    }
}

/// Places, acks and fills it.
fn round(executor: &mut Executor, out: &mut Out, side: Side) -> OrderId {
    let id = send(executor, out, side);
    executor.on_reply(NOW, Reply::Placed(id), out);
    let (recorded, lines) = match side {
        Side::Buy => (BUY, [3, 4]),
        Side::Sell => (SELL, [6, 7]),
    };
    stream(executor, out, recorded, id, &lines);
    id
}

fn on_record(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

fn sent(id: OrderId, side: &str) -> String {
    format!(
        r#"{{
      "id": "{id}",
      "symbol": "BTCUSDT",
      "side": "{side}",
      "quantity": "0.0001",
      "sent_at": "2026-11-30T23:37:13Z",
      "trades": []
    }}"#
    )
}

fn held_after(buy: OrderId) -> String {
    format!(
        r#""BTCUSDT": {{
      "position": "0.0001",
      "order": "{buy}",
      "price": "59719.71",
      "at": "2026-11-30T23:37:14.141Z"
    }}"#
    )
}

#[test]
fn an_order_is_on_record_before_it_goes_out() {
    let temp = Temp::new("ahead");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    let id = send(&mut executor, &mut out, Side::Buy);
    assert!(matches!(out.requests[..], [ToVenue::Place { .. }]));
    assert_eq!(
        on_record(&path),
        format!(
            "{{\n  \"held\": {{}},\n  \"sent\": [\n    {}\n  ]\n}}",
            sent(id, "Buy")
        )
    );
}

#[test]
fn a_fill_moves_the_position_and_ends_the_order() {
    let temp = Temp::new("round_trip");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    let buy = round(&mut executor, &mut out, Side::Buy);
    assert_eq!(
        on_record(&path),
        format!(
            "{{\n  \"held\": {{\n    {}\n  }},\n  \"sent\": []\n}}",
            held_after(buy)
        )
    );
    round(&mut executor, &mut out, Side::Sell);
    assert_eq!(on_record(&path), "{\n  \"held\": {},\n  \"sent\": []\n}");
}

/// Bought, then a sell sent and the run gone before Binance answered.
#[test]
fn what_a_crash_leaves_comes_back() {
    let temp = Temp::new("crash");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    let buy = round(&mut executor, &mut out, Side::Buy);
    let sell = send(&mut executor, &mut out, Side::Sell);
    drop(executor);

    let journal = Journal::open(&path).unwrap();
    let held = journal.held();
    assert_eq!(held.len(), 1);
    let fill = &held[0];
    assert_eq!(fill.order_id(), buy);
    assert_eq!(fill.instrument(), instruments::btc_usdt().instrument);
    assert_eq!(fill.side(), Side::Buy);
    assert_eq!(fill.quantity().qty().to_string(), "0.0001");
    assert_eq!(fill.price().to_string(), "59719.71");
    assert_eq!(fill.timestamp().to_string(), "2026-11-30T23:37:14.141Z");
    let unsettled = journal.unsettled();
    assert_eq!(unsettled.len(), 1);
    assert_eq!(unsettled[0].id, sell);
    assert_eq!(unsettled[0].listed.symbol, "BTCUSDT");
    assert_eq!(unsettled[0].sent_at.to_string(), "2026-11-30T23:37:13Z");
}

/// The second buy as a lookup finds it: demo's buy whose placing timed out, a trade of its own,
/// at 59578.01. The first was at 59719.71: the position is held at their average.
#[test]
fn a_second_buy_adds_to_the_position() {
    let temp = Temp::new("adds");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    let first = round(&mut executor, &mut out, Side::Buy);
    let second = send(&mut executor, &mut out, Side::Buy);
    let orders: Vec<GetOrderResponse> =
        serde_json::from_str(include_str!("fixtures/demo-unknown-orders.json")).unwrap();
    let trades: Vec<MyTradesResponseInner> =
        serde_json::from_str(include_str!("fixtures/demo-unknown-trades.json")).unwrap();
    let state = order_state(&orders[0]).unwrap();
    let trade = trade(&trades[0], &instruments::btc_usdt(), second).unwrap();
    let found = Reply::LookedUp(second, Ok(Some((state, vec![trade]))));
    executor.on_reply(NOW, found, &mut out);
    assert_eq!(
        on_record(&path),
        format!(
            "{{\n  \"held\": {{\n    {}\n  }},\n  \"sent\": []\n}}",
            held_after(first)
                .replace("0.0001", "0.0002")
                .replace("59719.71", "59648.86")
        )
    );
}

#[test]
fn a_second_run_on_the_same_journal_is_refused() {
    let temp = Temp::new("lock");
    let path = temp.file("demo-cycle.json");
    let first = Journal::open(&path).unwrap();
    assert_eq!(
        Journal::open(&path).unwrap_err(),
        format!("{}: in use by another run", path.display())
    );
    drop(first);
    Journal::open(&path).unwrap();
}

#[test]
fn an_order_that_cant_be_put_on_record_isnt_sent() {
    let temp = Temp::new("ahead_fails");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    fs::remove_dir_all(path.parent().unwrap()).unwrap();
    let mut id = None;
    let lines = log_lines::lines(|| id = Some(send(&mut executor, &mut out, Side::Buy)));
    assert_eq!(
        lines,
        ["ERROR the journal can't be written: the order isn't sent"]
    );
    assert!(out.requests.is_empty());
    let rejected = out.events.pop_back().unwrap().1;
    let ExecEvent::Reject(rejected, RejectReason::Venue(why)) = rejected else {
        panic!("{rejected:?}");
    };
    assert_eq!(Some(rejected), id);
    assert_eq!(
        why,
        "not sent, the journal can't be written: No such file or directory (os error 2)"
    );
    assert_eq!(executor.in_flight(), 0);

    // It isn't on record either.
    fs::create_dir(path.parent().unwrap()).unwrap();
    let next = send(&mut executor, &mut out, Side::Buy);
    assert_eq!(
        on_record(&path),
        format!(
            "{{\n  \"held\": {{}},\n  \"sent\": [\n    {}\n  ]\n}}",
            sent(next, "Buy")
        )
    );
}

#[test]
fn a_fill_that_cant_be_put_on_record_still_counts() {
    let temp = Temp::new("fill_fails");
    let path = temp.file("demo-cycle.json");
    let (mut executor, mut out) = subscribed(Journal::open(&path).unwrap());
    let buy = send(&mut executor, &mut out, Side::Buy);
    executor.on_reply(NOW, Reply::Placed(buy), &mut out);
    fs::remove_dir_all(path.parent().unwrap()).unwrap();
    let lines = log_lines::lines(|| stream(&mut executor, &mut out, BUY, buy, &[3, 4]));
    assert_eq!(
        lines,
        [
            "ERROR the journal can't be written: behind until the next write",
            "ERROR the journal can't be written: behind until the next write"
        ]
    );
    assert!(matches!(out.events.back(), Some((_, ExecEvent::Fill(_)))));

    // The next write carries it.
    fs::create_dir(path.parent().unwrap()).unwrap();
    let sell = send(&mut executor, &mut out, Side::Sell);
    assert_eq!(
        on_record(&path),
        format!(
            "{{\n  \"held\": {{\n    {}\n  }},\n  \"sent\": [\n    {}\n  ]\n}}",
            held_after(buy),
            sent(sell, "Sell")
        )
    );
}
