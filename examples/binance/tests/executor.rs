//! The executor's bookkeeping on recorded messages: what goes to Binance, what comes back out.
//!
//! Orders get fresh ids, so the recorded client ids are swapped for them.

use std::time::Duration;

use binance_example::account::{OrderState, order_state, trade};
use binance_example::executor::{Executor, Out, Reply, ToVenue, near_limits};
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
            ToVenue::Resolve { listed, .. } => format!("resolve on {}", listed.symbol),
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

/// A demo buy that timed out on our side (a 750 ms client timeout) and that Binance placed and
/// filled anyway: the stream's `NEW`, `TRADE` and balances, and the lookup 6 s later over REST.
const TIMED_OUT: &str = include_str!("fixtures/demo-unknown-user_stream.jsonl");
const TIMED_OUT_ID: &str = "01a22f58-c115-77b5-8605-a9e1b6adf435";
const TIMED_OUT_ORDERS: &str = include_str!("fixtures/demo-unknown-orders.json");
const TIMED_OUT_TRADES: &str = include_str!("fixtures/demo-unknown-trades.json");
/// Its `T`, 2026-12-01T00:04:36.300Z, in ns.
const TIMED_OUT_T: i64 = 1_796_090_676_300_000_000;

/// The answer to the demo buy, as the SDK put it (the URL cut).
const TIMED_OUT_ERROR: &str = "Connector client error: HTTP request failed: error sending \
                               request for url (…): operation timed out";

/// Sends a buy whose placing gets no answer.
fn unanswered(executor: &mut Executor, out: &mut Out) -> OrderId {
    let order = buy();
    let id = order.order_id();
    executor.submit(NOW, Request::SendOrder(order), out);
    requests(out);
    executor.on_reply(NOW, Reply::Unknown(id, TIMED_OUT_ERROR.to_string()), out);
    id
}

fn not_found() -> Vec<String> {
    ["6s", "12s", "20s", "30s"]
        .map(|at| format!("{at} later: not found"))
        .to_vec()
}

fn timed_out_rest(id: OrderId) -> (OrderState, Vec<Trade>) {
    recorded_rest(
        TIMED_OUT_ORDERS,
        TIMED_OUT_TRADES,
        instruments::btc_usdt(),
        id,
    )
}

/// No answer says nothing about the order: it stays in flight and is looked up. Here the stream
/// tells first, and the lookup finds nothing new.
#[test]
fn an_order_that_timed_out_and_was_filled_comes_from_the_stream_once() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    assert!(out.events.is_empty());
    assert_eq!(requests(&mut out), ["resolve on BTCUSDT"]);
    assert_eq!(executor.in_flight(), 1);
    for n in 0..3 {
        executor.on_user(line(TIMED_OUT, n, TIMED_OUT_ID, id), &mut out);
    }
    assert_eq!(
        events(&mut out),
        [
            format!("{TIMED_OUT_T} ack"),
            format!("{TIMED_OUT_T} fill Buy 0.0001 @ 59578.01"),
        ]
    );
    executor.on_reply(
        NOW + 1,
        Reply::LookedUp(id, Ok(Some(timed_out_rest(id)))),
        &mut out,
    );
    assert!(out.events.is_empty() && out.requests.is_empty());
    assert_eq!(executor.in_flight(), 0);
}

/// The same order with the stream silent: the lookup reports it, and the stream coming late
/// adds nothing.
#[test]
fn an_order_that_timed_out_and_was_filled_comes_from_the_lookup_once() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    requests(&mut out);
    executor.on_reply(
        NOW + 1,
        Reply::LookedUp(id, Ok(Some(timed_out_rest(id)))),
        &mut out,
    );
    assert_eq!(
        events(&mut out),
        [
            format!("{} ack", NOW + 1),
            format!("{TIMED_OUT_T} fill Buy 0.0001 @ 59578.01"),
        ]
    );
    assert_eq!(executor.in_flight(), 0);
    for n in 0..3 {
        executor.on_user(line(TIMED_OUT, n, TIMED_OUT_ID, id), &mut out);
    }
    assert!(out.events.is_empty());
}

#[test]
fn an_order_never_found_is_rejected() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    requests(&mut out);
    executor.on_reply(
        NOW + 1,
        Reply::NotFound(id, Duration::from_secs(30), not_found()),
        &mut out,
    );
    assert_eq!(
        events(&mut out),
        [format!(
            "{} reject Venue(\"no answer when placed, and Binance didn't know the order 30s \
             later\")",
            NOW + 1
        )]
    );
    assert_eq!(executor.in_flight(), 0);
}

/// The stream acked it: it exists, whatever the lookups said.
#[test]
fn an_order_the_stream_reported_is_not_rejected() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    requests(&mut out);
    executor.on_user(line(ROUND_TRIP, 0, BUY, id), &mut out);
    events(&mut out);
    executor.on_reply(
        NOW + 1,
        Reply::NotFound(id, Duration::from_secs(30), not_found()),
        &mut out,
    );
    assert!(out.events.is_empty());
    assert_eq!(executor.in_flight(), 1);
}

/// The panic's message, from running `f`.
fn panic_message(f: impl FnOnce()) -> String {
    let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).unwrap_err();
    error.downcast::<String>().map(|m| *m).unwrap()
}

/// Its ack only gets logged; its trade means Binance traded what the OMS was told never
/// existed. The demo buy that timed out, had its lookups not found it.
#[test]
fn a_trade_of_an_order_given_up_panics_with_its_history() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    requests(&mut out);
    executor.on_reply(
        NOW + 1,
        Reply::NotFound(id, Duration::from_secs(30), not_found()),
        &mut out,
    );
    events(&mut out);
    executor.on_user(line(TIMED_OUT, 0, TIMED_OUT_ID, id), &mut out);
    assert!(out.events.is_empty());
    let message =
        panic_message(|| executor.on_user(line(TIMED_OUT, 1, TIMED_OUT_ID, id), &mut out));
    assert_eq!(
        message.replace(&id.to_string(), "<id>"),
        format!(
            "Binance traded order <id> after we rejected it as never placed: trade 359063366 of \
             0.0001 Buy @ 59578.01; sent at 2026-11-30T18:40:00Z: market Buy 0.0001 BTCUSDT; no \
             answer: {TIMED_OUT_ERROR}; 6s later: not found; 12s later: not found; 20s later: not \
             found; 30s later: not found"
        )
    );
}

/// The stream may have missed the trade while it was down: the lookup after it brings it.
#[test]
#[should_panic(expected = "after we rejected it as never placed")]
fn a_trade_of_an_order_given_up_found_after_a_resubscription_panics() {
    let (mut executor, mut out) = subscribed();
    let id = unanswered(&mut executor, &mut out);
    requests(&mut out);
    executor.on_reply(
        NOW + 1,
        Reply::NotFound(id, Duration::from_secs(30), not_found()),
        &mut out,
    );
    reconnected(&mut executor, &mut out);
    assert_eq!(requests(&mut out), ["look up on BTCUSDT"]);
    executor.on_reply(
        NOW + 2,
        Reply::LookedUp(id, Ok(Some(timed_out_rest(id)))),
        &mut out,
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

/// The rate-limit headers of a demo order's answer (2026-12-07), with `counts` for the used
/// weight per minute, orders per 10 s and orders per day, as the SDK reads them.
fn used(counts: [u32; 3]) -> Vec<binance_sdk::models::RestApiRateLimit> {
    let [weight, orders_10s, orders_day] = counts.map(|n| n.to_string());
    let headers = std::collections::HashMap::from([
        ("x-mbx-order-count-10s".to_string(), orders_10s),
        ("x-mbx-order-count-1d".to_string(), orders_day),
        ("x-mbx-used-weight".to_string(), weight.clone()),
        ("x-mbx-used-weight-1m".to_string(), weight),
        (
            "x-mbx-uuid".to_string(),
            "6de5a43d-e636-4f2a-8ee2-91980b12cd14".to_string(),
        ),
    ]);
    binance_sdk::common::utils::parse_rate_limit_headers(&headers)
}

#[test]
fn demo_s_answer_is_far_from_every_limit() {
    assert!(near_limits(&used([21, 1, 3])).is_empty());
}

#[test]
fn a_limit_is_warned_about_from_80_percent() {
    assert!(near_limits(&used([4799, 79, 159_999])).is_empty());
    let mut warnings = near_limits(&used([4800, 80, 160_000]));
    warnings.sort();
    assert_eq!(
        warnings,
        [
            "rate limit: 160000 of 200000 orders per day used",
            "rate limit: 4800 of 6000 request weight per minute used",
            "rate limit: 80 of 100 orders per 10 s used",
        ]
    );
}
