//! The data ends with a position held: the portfolio says how much, and its entry is the
//! average of the simulated fills that built it.

use super::run_script;
use crate::common::spy;

#[test]
fn a_position_open_at_the_end_is_held_at_its_fills_average() {
    let (trace, oms, pf) = run_script(&["100", "101", "102", "103"], &[1, 1, 2, 2]);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 1",
            "01:00.000  send Market Buy 1",
            "01:00.200  ack",
            "02:00.000  candle 101, held 0, want 1",
            "02:00.200  fill Buy 1 @ 101, held 1",
            "03:00.000  candle 102, held 1, want 2",
            "03:00.000  send Market Buy 1",
            "03:00.200  ack",
            "04:00.000  candle 103, held 1, want 2",
            "04:00.200  fill Buy 1 @ 103, held 2",
        ]
    );
    assert_eq!(pf.holding(&spy()).to_string(), "2 at 102");
    assert_eq!(pf.fills().len(), 2);
    assert!(oms.is_empty(), "nothing is left working");
}
