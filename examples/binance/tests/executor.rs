//! The executor's bookkeeping on recorded messages: what goes to Binance, what comes back out.
//!
//! Orders get fresh ids, so the recorded client ids are swapped for them.

use binance_example::account::{OrderState, order_state, trade};
use binance_example::executor::{Executor, Out, Reply, ToVenue};
use binance_example::instruments::{self, Listed};
use binance_example::user_feed::{Reason, UserEvent};
use binance_example::user_stream::{Trade, parse};
use binance_sdk::spot::rest_api::{GetOrderResponse, MyTradesResponseInner};
use oms::OrderId;
use oms::order::{New, Order, OrderBuilder, OrderType};
use oms::protocol::{ExecEvent, RejectReason, Request};
use tradeprim::Side;
use tradeprim::position::NonZeroQuantity;
use tradeprim::price::Price;

/// A demo market buy and sell of 0.0001 BTCUSDT: `NEW`, `TRADE`, balances, for each.
const ROUND_TRIP: &str = include_str!("fixtures/demo-round_trip_2-user_stream.jsonl");
const BUY: &str = "01a22dc9-f8f2-71fb-80e3-78b3c7112835";
/// The same buy over REST.
const ORDERS: &str = include_str!("fixtures/demo-round_trip_2-orders.json");
const TRADES: &str = include_str!("fixtures/demo-round_trip_2-trades.json");
/// A testnet market sell of 0.01 BTCEUR in two trades: `NEW`, `TRADE`, `TRADE`, balances.
const PARTIAL_FILL: &str = include_str!("fixtures/testnet-user_stream-partial_fill.jsonl");
const PARTIAL: &str = "01a218d5-e90e-704f-82b3-d793d8befbaa";

/// The buy's `NEW` and `TRADE` time, 2026-11-30T18:49:01.045Z, in ns.
const BUY_T: i64 = 1_796_064_541_045_000_000;
/// An earlier time for the queue's clock.
const NOW: i64 = 1_796_064_000_000_000_000;

fn market(listed: Listed, side: Side, quantity: &str) -> Order<New> {
    let quantity = NonZeroQuantity::new(quantity.parse().unwrap()).unwrap();
    OrderBuilder::new(listed.instrument, side, quantity)
        .verify()
        .unwrap()
        .build()
}

fn buy() -> Order<New> {
    market(instruments::btc_usdt(), Side::Buy, "0.0001")
}

/// Line `n` of a recording, as an update of order `id`.
fn line(recording: &str, n: usize, recorded: &str, id: OrderId) -> UserEvent {
    let raw = recording
        .lines()
        .nth(n)
        .unwrap()
        .replace(recorded, &id.to_string());
    UserEvent::Update(parse(&raw).expect("parses"))
}

/// What the recorded buy looks like over REST, for order `id`.
fn looked_up(id: OrderId) -> (OrderState, Vec<Trade>) {
    recorded_rest(ORDERS, TRADES, instruments::btc_usdt(), id)
}

/// The first recorded order and its trades, for order `id`.
fn recorded_rest(
    orders: &str,
    trades: &str,
    listed: Listed,
    id: OrderId,
) -> (OrderState, Vec<Trade>) {
    let orders: Vec<GetOrderResponse> = serde_json::from_str(orders).unwrap();
    let trades: Vec<MyTradesResponseInner> = serde_json::from_str(trades).unwrap();
    let state = order_state(&orders[0]).unwrap();
    let trades = trades
        .iter()
        .filter(|t| t.order_id == Some(state.venue_id))
        .map(|t| trade(t, &listed, id).unwrap())
        .collect();
    (state, trades)
}

/// The events taken out of `out`, one line each.
fn events(out: &mut Out) -> Vec<String> {
    out.events
        .drain(..)
        .map(|(ts, event)| match event {
            ExecEvent::Ack(_) => format!("{ts} ack"),
            ExecEvent::Fill(f) => format!(
                "{ts} fill {:?} {} @ {}",
                f.side(),
                f.quantity().qty(),
                f.price()
            ),
            ExecEvent::Reject(_, reason) => format!("{ts} reject {reason:?}"),
            ExecEvent::Expired(_, _) => format!("{ts} expired"),
            ExecEvent::CancelResponse(_, done) => format!("{ts} cancel {done}"),
        })
        .collect()
}

/// The requests taken out of `out`, one line each.
fn requests(out: &mut Out) -> Vec<String> {
    out.requests
        .drain(..)
        .map(|request| match request {
            ToVenue::Place { order, listed } => format!(
                "place {} {:?} {}",
                listed.symbol,
                order.side(),
                order.quantity().qty()
            ),
            ToVenue::LookUp { listed, .. } => format!("look up on {}", listed.symbol),
        })
        .collect()
}

fn subscribed() -> (Executor, Out) {
    let mut executor = Executor::new();
    let mut out = Out::default();
    executor.on_user(UserEvent::Subscribed, &mut out);
    assert!(out.events.is_empty() && out.requests.is_empty());
    (executor, out)
}

/// Sends `order`, which Binance takes.
fn placed(executor: &mut Executor, out: &mut Out, order: Order<New>) -> OrderId {
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), out);
    assert_eq!(requests(out).len(), 1);
    executor.on_reply(NOW, Reply::Placed(id), out);
    id
}

fn reconnected(executor: &mut Executor, out: &mut Out) {
    let reconnecting = UserEvent::Reconnecting {
        reason: Reason::NotSubscribed,
        after: std::time::Duration::from_secs(1),
    };
    executor.on_user(reconnecting, out);
    executor.on_user(UserEvent::Subscribed, out);
}

const DOWN: &str = "reject Venue(\"the user data stream is down: nothing would follow the order\")";

#[test]
fn an_order_is_placed_and_its_reports_come_from_the_stream() {
    let (mut executor, mut out) = subscribed();
    let order = buy();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), &mut out);
    assert_eq!(requests(&mut out), ["place BTCUSDT Buy 0.0001"]);
    executor.on_reply(NOW, Reply::Placed(id), &mut out);
    for n in 0..3 {
        executor.on_user(line(ROUND_TRIP, n, BUY, id), &mut out);
    }
    assert_eq!(
        events(&mut out),
        [
            format!("{BUY_T} ack"),
            format!("{BUY_T} fill Buy 0.0001 @ 58430.87"),
        ]
    );
    assert!(out.requests.is_empty());
    assert_eq!(executor.in_flight(), 0);
}

/// An order is over with the trade that fills it, not with the first.
#[test]
fn a_partial_fill_leaves_the_order_in_flight() {
    let (mut executor, mut out) = subscribed();
    let order = market(instruments::btc_eur(), Side::Sell, "0.01");
    let id = placed(&mut executor, &mut out, order);
    executor.on_user(line(PARTIAL_FILL, 0, PARTIAL, id), &mut out);
    executor.on_user(line(PARTIAL_FILL, 1, PARTIAL, id), &mut out);
    assert_eq!(executor.in_flight(), 1);
    executor.on_user(line(PARTIAL_FILL, 2, PARTIAL, id), &mut out);
    assert_eq!(executor.in_flight(), 0);
    assert_eq!(
        events(&mut out),
        [
            "1795713002035000000 ack",
            "1795713002035000000 fill Sell 0.00055 @ 55193.76",
            "1795713002035000000 fill Sell 0.00945 @ 55188.24",
        ]
    );
}

#[test]
fn nothing_goes_out_before_the_first_subscription() {
    let mut executor = Executor::new();
    let mut out = Out::default();
    executor.submit(NOW, Request::SendOrder(buy()), &mut out);
    assert_eq!(events(&mut out), [format!("{NOW} {DOWN}")]);
    assert!(out.requests.is_empty());
    assert_eq!(executor.in_flight(), 0);
}

#[test]
fn orders_are_refused_while_the_stream_reconnects() {
    let (mut executor, mut out) = subscribed();
    let reconnecting = UserEvent::Reconnecting {
        reason: Reason::NotSubscribed,
        after: std::time::Duration::from_secs(1),
    };
    executor.on_user(reconnecting, &mut out);
    executor.submit(NOW, Request::SendOrder(buy()), &mut out);
    assert_eq!(events(&mut out), [format!("{NOW} {DOWN}")]);
    executor.on_user(UserEvent::Subscribed, &mut out);
    executor.submit(NOW, Request::SendOrder(buy()), &mut out);
    assert_eq!(requests(&mut out), ["place BTCUSDT Buy 0.0001"]);
}

#[test]
fn binance_refusing_the_order_is_a_reject() {
    let (mut executor, mut out) = subscribed();
    let order = buy();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), &mut out);
    let why = "Bad request: insufficient balance".to_string();
    executor.on_reply(NOW + 1, Reply::Refused(id, why), &mut out);
    assert_eq!(
        events(&mut out),
        [format!(
            "{} reject Venue(\"Bad request: insufficient balance\")",
            NOW + 1
        )]
    );
    assert_eq!(executor.in_flight(), 0);
}

/// No answer says nothing about the order: it stays in flight and the stream says what became
/// of it.
#[test]
fn an_unknown_answer_leaves_it_to_the_stream() {
    let (mut executor, mut out) = subscribed();
    let order = buy();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), &mut out);
    requests(&mut out);
    executor.on_reply(NOW, Reply::Unknown(id, "timed out".to_string()), &mut out);
    assert!(out.events.is_empty() && out.requests.is_empty());
    assert_eq!(executor.in_flight(), 1);
    executor.on_user(line(ROUND_TRIP, 0, BUY, id), &mut out);
    executor.on_user(line(ROUND_TRIP, 1, BUY, id), &mut out);
    assert_eq!(
        events(&mut out),
        [
            format!("{BUY_T} ack"),
            format!("{BUY_T} fill Buy 0.0001 @ 58430.87"),
        ]
    );
}

/// Acked before the stream dropped, filled while it was down: the lookup brings the fill, and
/// the same trade coming over the stream later goes nowhere.
#[test]
fn after_a_resubscription_what_was_missed_is_looked_up_once() {
    let (mut executor, mut out) = subscribed();
    let id = placed(&mut executor, &mut out, buy());
    executor.on_user(line(ROUND_TRIP, 0, BUY, id), &mut out);
    assert_eq!(events(&mut out), [format!("{BUY_T} ack")]);

    reconnected(&mut executor, &mut out);
    assert_eq!(requests(&mut out), ["look up on BTCUSDT"]);
    let later = NOW + 5;
    executor.on_reply(
        later,
        Reply::LookedUp(id, Ok(Some(looked_up(id)))),
        &mut out,
    );
    // Acked again: the OMS lets an ack of an order it has working go by.
    assert_eq!(
        events(&mut out),
        [
            format!("{later} ack"),
            format!("{BUY_T} fill Buy 0.0001 @ 58430.87"),
        ]
    );
    assert_eq!(executor.in_flight(), 0);

    executor.on_user(line(ROUND_TRIP, 1, BUY, id), &mut out);
    assert!(out.events.is_empty());
}

/// The first of two trades came over the stream before it dropped; the lookup brings both, and
/// only the second goes out, ending the order (`FILLED`).
#[test]
fn a_trade_from_the_stream_is_not_repeated_by_the_lookup() {
    let (mut executor, mut out) = subscribed();
    let order = market(instruments::btc_eur(), Side::Sell, "0.01");
    let id = placed(&mut executor, &mut out, order);
    executor.on_user(line(PARTIAL_FILL, 0, PARTIAL, id), &mut out);
    executor.on_user(line(PARTIAL_FILL, 1, PARTIAL, id), &mut out);
    events(&mut out);

    reconnected(&mut executor, &mut out);
    requests(&mut out);
    let found = recorded_rest(
        include_str!("fixtures/testnet-partial_fill-orders.json"),
        include_str!("fixtures/testnet-partial_fill-trades.json"),
        instruments::btc_eur(),
        id,
    );
    assert_eq!(found.1.len(), 2);
    executor.on_reply(NOW, Reply::LookedUp(id, Ok(Some(found))), &mut out);
    assert_eq!(
        events(&mut out),
        [
            format!("{NOW} ack"),
            "1795713002035000000 fill Sell 0.00945 @ 55188.24".to_string(),
        ]
    );
    assert_eq!(executor.in_flight(), 0);
}

/// Nothing of the order seen on the stream: the lookup acks it too.
#[test]
fn a_lookup_acks_an_order_the_stream_never_reported() {
    let (mut executor, mut out) = subscribed();
    let id = placed(&mut executor, &mut out, buy());
    reconnected(&mut executor, &mut out);
    requests(&mut out);
    executor.on_reply(NOW, Reply::LookedUp(id, Ok(Some(looked_up(id)))), &mut out);
    assert_eq!(
        events(&mut out),
        [
            format!("{NOW} ack"),
            format!("{BUY_T} fill Buy 0.0001 @ 58430.87"),
        ]
    );
}

/// Placed before a resubscription, answered after it: its reports may have gone by unseen.
#[test]
fn an_order_answered_after_a_resubscription_is_looked_up() {
    let (mut executor, mut out) = subscribed();
    let order = buy();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), &mut out);
    requests(&mut out);
    reconnected(&mut executor, &mut out);
    assert_eq!(requests(&mut out), ["look up on BTCUSDT"]);
    // Not there yet.
    executor.on_reply(NOW, Reply::LookedUp(id, Ok(None)), &mut out);
    assert!(out.events.is_empty() && out.requests.is_empty());

    executor.on_reply(NOW, Reply::Placed(id), &mut out);
    assert_eq!(requests(&mut out), ["look up on BTCUSDT"]);
}

/// A made-up state: no expired order has been recorded.
#[test]
fn a_lookup_ends_an_expired_order() {
    let (mut executor, mut out) = subscribed();
    let id = placed(&mut executor, &mut out, buy());
    reconnected(&mut executor, &mut out);
    requests(&mut out);
    let state = OrderState {
        venue_id: 1,
        status: "EXPIRED".to_string(),
        filled: "0".parse().unwrap(),
    };
    executor.on_reply(
        NOW,
        Reply::LookedUp(id, Ok(Some((state, vec![])))),
        &mut out,
    );
    assert_eq!(
        events(&mut out),
        [format!("{NOW} ack"), format!("{NOW} expired")]
    );
    assert_eq!(executor.in_flight(), 0);
}

#[test]
fn only_market_orders() {
    let (mut executor, mut out) = subscribed();
    let quantity = NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap();
    let limit = OrderType::Limit(Price::from_str_unchecked("50000"));
    let order = OrderBuilder::new(instruments::btc_usdt().instrument, Side::Buy, quantity)
        .with_order_type(limit)
        .verify()
        .unwrap()
        .build();
    executor.submit(NOW, Request::SendOrder(order), &mut out);
    let [(ts, ExecEvent::Reject(_, RejectReason::UnsupportedOrderType(t)))] =
        out.events.make_contiguous()
    else {
        panic!("expected one reject, got {:?}", out.events);
    };
    assert_eq!((*ts, *t), (NOW, limit));
    assert!(out.requests.is_empty());
}

#[test]
#[should_panic(expected = "user data stream lost")]
fn losing_the_stream_panics() {
    let (mut executor, mut out) = subscribed();
    let lost = UserEvent::Lost {
        blind: std::time::Duration::from_secs(600),
        reason: Reason::NotSubscribed,
    };
    executor.on_user(lost, &mut out);
}
