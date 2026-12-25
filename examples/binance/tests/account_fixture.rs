//! REST answers read into our types, on recordings: a trade read from REST must be the trade
//! the user stream reported.

use binance_example::account::{Balance, balance, order_state, trade};
use binance_example::instruments::{self, Listed};
use binance_example::user_stream::{Trade, Update, parse};
use binance_sdk::spot::rest_api::{
    GetAccountResponseBalancesInner, GetOrderResponse, MyTradesResponseInner,
};
use instrid::asset::Asset;
use oms::OrderId;
use tradeprim::currency::Currency;

/// The stream's trades in a recording.
fn streamed(recording: &str) -> Vec<Trade> {
    recording
        .lines()
        .filter_map(
            |line| match parse(line, instruments::symbols()).expect("parses") {
                Update::Fill { trade, .. } => Some(trade),
                _ => None,
            },
        )
        .collect()
}

/// The REST trades of the recorded orders, each order found by Binance's id for it.
fn fetched(orders: &str, trades: &str, listed: &Listed) -> Vec<Trade> {
    let orders: Vec<GetOrderResponse> = serde_json::from_str(orders).unwrap();
    let trades: Vec<MyTradesResponseInner> = serde_json::from_str(trades).unwrap();
    trades
        .iter()
        .map(|t| {
            let order = orders
                .iter()
                .find(|o| o.order_id == t.order_id)
                .expect("the trade's order");
            let id: OrderId = order.client_order_id.as_ref().unwrap().parse().unwrap();
            trade(t, listed, id).expect("parses")
        })
        .collect()
}

/// A demo market buy and sell of 0.0001 BTCUSDT, recorded on the stream and then over REST.
#[test]
fn a_round_trip_reads_the_same_from_rest_and_the_stream() {
    let rest = fetched(
        include_str!("fixtures/demo-round_trip_2-orders.json"),
        include_str!("fixtures/demo-round_trip_2-trades.json"),
        &instruments::btc_usdt(),
    );
    assert_eq!(
        rest,
        streamed(include_str!("fixtures/demo-round_trip_2-user_stream.jsonl"))
    );
    let ids: Vec<i64> = rest.iter().map(|t| t.id).collect();
    assert_eq!(ids, [358_855_282, 358_855_286]);
}

/// The testnet BTCEUR sell that took two bid levels: two trades both ways.
#[test]
fn a_partial_fill_reads_the_same_from_rest_and_the_stream() {
    let rest = fetched(
        include_str!("fixtures/testnet-partial_fill-orders.json"),
        include_str!("fixtures/testnet-partial_fill-trades.json"),
        &instruments::btc_eur(),
    );
    assert_eq!(
        rest,
        streamed(include_str!(
            "fixtures/testnet-user_stream-partial_fill.jsonl"
        ))
    );
    let ids: Vec<i64> = rest.iter().map(|t| t.id).collect();
    assert_eq!(ids, [43_765, 43_766]);
}

#[test]
fn a_filled_order_and_its_venue_id() {
    let orders: Vec<GetOrderResponse> =
        serde_json::from_str(include_str!("fixtures/testnet-partial_fill-orders.json")).unwrap();
    let state = order_state(&orders[0]).expect("parses");
    assert_eq!(
        (
            state.venue_id,
            state.status.as_str(),
            state.filled.to_string()
        ),
        (7_119_401, "FILLED", "0.01".to_string())
    );
}

fn balances(recording: &str) -> Vec<Balance> {
    let raw: Vec<GetAccountResponseBalancesInner> = serde_json::from_str(recording).unwrap();
    raw.iter().map(|b| balance(b).expect("parses")).collect()
}

fn summary(balances: &[Balance]) -> Vec<String> {
    balances
        .iter()
        .map(|b| {
            format!(
                "{} {:?} free {} locked {}",
                b.name, b.asset, b.free, b.locked
            )
        })
        .collect()
}

#[test]
fn demo_balances() {
    assert_eq!(
        summary(&balances(include_str!("fixtures/demo-balances.json"))),
        [
            "BTC Some(Crypto(\"BTC\")) free 0.0499596 locked 0",
            "USDT Some(Crypto(\"USDT\")) free 1969.06379935 locked 0",
            "USDC Some(Crypto(\"USDC\")) free 5000 locked 0",
        ]
    );
}

/// EUR is the currency BTCEUR quotes in; a name `Asset` can't hold is kept by name only.
#[test]
fn testnet_balances_with_odd_names() {
    let balances = balances(include_str!("fixtures/testnet-balances-sample.json"));
    let eur = balances.iter().find(|b| b.name == "EUR").unwrap();
    assert_eq!(eur.asset, Some(Asset::currency(Currency::eur())));
    let test_coin = balances.iter().find(|b| b.name == "这是测试币").unwrap();
    assert_eq!(test_coin.asset, None);
    let long = balances.iter().find(|b| b.name == "BROCCOLI714").unwrap();
    assert_eq!(long.asset, Some(Asset::crypto("BROCCOLI714").unwrap()));
}
