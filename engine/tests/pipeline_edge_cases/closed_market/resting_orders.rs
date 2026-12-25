//! Limit orders while the market is closed: a new one waits like a market order, a cancel goes
//! out.

use tradeprim::Side;

use super::run_resting_sessions;
use crate::common::Step;

const DATA: [(i64, &str); 4] = [(1, "100"), (2, "100"), (10, "100"), (11, "100")];

#[test]
fn a_new_limit_order_waits() {
    let (trace, _, _) = run_resting_sessions(
        &DATA,
        &[2],
        &[
            Step::Wait,
            Step::Place(Side::Buy, "90"),
            Step::Wait,
            Step::Wait,
        ],
    );

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100/100/100/100, held 0, wait",
            "02:00.000  market closed",
            "02:00.000  candle 100/100/100/100, held 0, place Buy 1 @ 90",
            "10:00.000  candle 100/100/100/100, held 0, wait",
            "10:00.000  market open",
            "10:00.000  send Limit 90 Buy 1",
            "10:00.200  ack",
            "11:00.000  candle 100/100/100/100, held 0, wait",
        ]
    );
}

#[test]
fn a_cancel_goes_out() {
    let (trace, oms, _) = run_resting_sessions(
        &DATA,
        &[2],
        &[
            Step::Place(Side::Buy, "90"),
            Step::Drop,
            Step::Wait,
            Step::Wait,
        ],
    );

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100/100/100/100, held 0, place Buy 1 @ 90",
            "01:00.000  send Limit 90 Buy 1",
            "01:00.200  ack",
            "02:00.000  market closed",
            "02:00.000  candle 100/100/100/100, held 0, drop",
            "02:00.000  send cancel",
            "02:00.200  cancelled",
            "10:00.000  candle 100/100/100/100, held 0, wait",
            "10:00.000  market open",
            "11:00.000  candle 100/100/100/100, held 0, wait",
        ]
    );
    assert!(oms.is_empty());
}
