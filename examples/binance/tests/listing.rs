//! Our instruments as Binance lists them, from a real `exchangeInfo` answer (live, 2026-12-01).
//! The edited answers test what we do with a value, not what Binance sends.

mod log_lines;

use binance_example::instruments::{self, ExchangeInfo, Listed, from_exchange_info};
use instrid::spec::Spec;

const LIVE: &str = include_str!("fixtures/live-exchange_info.json");

fn listed(answer: &str) -> Result<Vec<Listed>, String> {
    let info: ExchangeInfo = serde_json::from_str(answer).unwrap();
    from_exchange_info(&info, &instruments::all()).map_err(|e| e.to_string())
}

fn show(listed: &Listed) -> String {
    let spec = &listed.spec;
    format!(
        "{} tick {} min {} step {} max {} min notional {}",
        listed.symbol,
        spec.tick_size_price(),
        spec.min_quantity(),
        spec.step_qty().step(),
        spec.max_quantity(),
        listed.min_notional
    )
}

/// The max is `MARKET_LOT_SIZE`'s, far below `LOT_SIZE`'s 9000 (900000 for BNB).
#[test]
fn the_live_answer_fills_each_instrument() {
    let lines = log_lines::lines(|| {
        let shown: Vec<String> = listed(LIVE).unwrap().iter().map(show).collect();
        assert_eq!(
            shown,
            [
                "BTCUSDT tick 0.01 min 0.00001 step 0.00001 max 162.89177506 min notional 5",
                "ETHUSDT tick 0.01 min 0.0001 step 0.0001 max 5584.70391213 min notional 5",
                "BNBUSDT tick 0.01 min 0.001 step 0.001 max 7276.53258158 min notional 5",
                "BTCEUR tick 0.01 min 0.00001 step 0.00001 max 1.95454221 min notional 5",
            ]
        );
    });
    assert!(lines.is_empty(), "{lines:?}");
}

#[test]
fn a_value_that_differs_from_ours_is_binances_and_logged() {
    let answer = LIVE.replacen(
        r#""tickSize":"0.01000000""#,
        r#""tickSize":"0.10000000""#,
        1,
    );
    let lines = log_lines::lines(|| {
        let tick = listed(&answer).unwrap()[0].spec.tick_size_price();
        assert_eq!(tick.to_string(), "0.1");
    });
    assert_eq!(
        lines,
        ["WARN Binance's value differs from ours, using Binance's"]
    );
}

#[test]
fn a_min_notional_not_applied_to_market_orders_is_zero() {
    let answer = LIVE.replace(r#""applyMinToMarket":true"#, r#""applyMinToMarket":false"#);
    assert!(
        listed(&answer)
            .unwrap()
            .iter()
            .all(|l| l.min_notional.to_string() == "0")
    );
}

#[test]
fn a_symbol_not_trading_refuses() {
    let answer = LIVE.replacen(r#""status":"TRADING""#, r#""status":"BREAK""#, 1);
    assert_eq!(listed(&answer), Err("BTCUSDT: not trading (BREAK)".into()));
}

/// A filter type we don't know is skipped; a filter we read that is missing refuses.
#[test]
fn an_unknown_filter_is_skipped_but_a_missing_one_refuses() {
    let answer = LIVE.replace(
        r#""filterType":"NOTIONAL""#,
        r#""filterType":"SOMETHING_NEW""#,
    );
    assert_eq!(listed(&answer), Err("BTCUSDT: no NOTIONAL filter".into()));
}

#[test]
fn a_symbol_missing_from_the_answer_refuses() {
    let answer = LIVE.replace(r#""symbol":"BTCEUR""#, r#""symbol":"BTCEURX""#);
    assert_eq!(
        listed(&answer),
        Err("BTCEUR: not in Binance's answer".into())
    );
}
