//! The backtest over a recording of the demo market data stream.

use std::time::Duration;

use binance_example::backtest::{self, Record};
use binance_example::instruments;
use binance_example::strategies::cycle::{Config, Cycle};
use engine::telemetry::SimClock;
use mdata::{Candle, HasTimestamp};
use tradeprim::quantity::Quantity;

const DEMO: &str = include_str!("../recordings/demo-BTCUSDT-kline_1s-1795657565.tsv");

/// Lines `numbers` of the demo recording, counted from 1.
fn lines(numbers: &[usize]) -> String {
    let all: Vec<&str> = DEMO.lines().collect();
    numbers
        .iter()
        .map(|n| format!("{}\n", all[n - 1]))
        .collect()
}

fn shown(candles: &[Record]) -> Vec<String> {
    candles
        .iter()
        .map(|c| format!("{} {}", c.timestamp().strftime("%H:%M:%S"), c.open()))
        .collect()
}

/// As the live queue hands them out: the connection opening, the reply to the subscription and
/// pings are not candles; a repeat is dropped, and so is a second without trades.
#[test]
fn the_candles_of_a_recording_are_those_live_would_see() {
    // 1 open, 2 the reply, 3 and 4 candles, 3 again, 18 a ping, 22 a second without trades, 23.
    let recording = lines(&[1, 2, 3, 4, 3, 18, 22, 23]);
    let candles = backtest::candles(&recording).unwrap();
    assert_eq!(
        shown(&candles),
        [
            "01:46:06 60731.96",
            "01:46:07 60731.96",
            "01:46:25 60738.01"
        ]
    );
    assert_eq!(backtest::candles(DEMO).unwrap().len(), 241);
}

#[test]
fn a_line_that_is_not_a_recording_line_says_which() {
    let recording = lines(&[1, 2]) + "not a line\n";
    assert_eq!(
        backtest::candles(&recording).unwrap_err().to_string(),
        "line 3: not `time<TAB>kind<TAB>payload`"
    );
}

/// Three cycles of 5 s over the demo recording: each market order fills at the next candle's
/// open, at its time and price; the run ends once the last cycle is over, minutes before the
/// recording does.
#[test]
fn the_cycle_strategy_over_the_demo_recording() {
    let mut cycle = Cycle::new(Config {
        instrument: instruments::btc_usdt().instrument,
        quantity: Quantity::from_str_unchecked("0.0002").non_zero().unwrap(),
        cycles: 3,
        phase: Duration::from_secs(5),
    });
    let candles = backtest::candles(DEMO).unwrap();
    let (oms, pf) = backtest::run(candles, &mut cycle, &SimClock::new());

    let fills: Vec<String> = pf
        .fills()
        .iter()
        .map(|fill| {
            format!(
                "{} {:?} {} @ {}",
                fill.timestamp().strftime("%H:%M:%S%.3f"),
                fill.side(),
                fill.quantity().qty(),
                fill.price()
            )
        })
        .collect();
    assert_eq!(
        fills,
        [
            "01:46:07.000 Buy 0.0002 @ 60731.96",
            "01:46:12.000 Sell 0.0002 @ 60748.25",
            "01:46:17.000 Buy 0.0002 @ 60751.44",
            "01:46:22.000 Sell 0.0002 @ 60749.76",
            "01:46:27.000 Buy 0.0002 @ 60744.12",
            "01:46:32.000 Sell 0.0002 @ 60754.91",
        ]
    );
    assert_eq!(backtest::result(&pf).to_string(), "0.00508");
    assert!(oms.unacked().is_empty() && oms.working().is_empty());
}
