//! The strategy changes its mind on a session's last candle. An order sent then would reach a
//! closed market: one venue rejects it, another holds it overnight and fills it at the open.
//! It waits here instead, and goes out only if it is still wanted on the next session's first
//! candle.

use super::run_sessions;
use crate::common::{position, spy};

/// Two sessions: minutes 1 and 2, then 10 to 12.
const DATA: [(i64, &str); 5] = [
    (1, "100"),
    (2, "101"),
    (10, "105"),
    (11, "106"),
    (12, "107"),
];

#[test]
fn an_entry_goes_out_after_the_next_sessions_first_candle() {
    let (trace, oms, pf) = run_sessions(&DATA, &[2], &[0, 1, 1, 1, 1], 0);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 0",
            "02:00.000  market closed",
            "02:00.000  candle 101, held 0, want 1",
            "10:00.000  candle 105, held 0, want 1",
            "10:00.000  market open",
            "10:00.000  send Market Buy 1",
            "10:00.200  ack",
            "11:00.000  candle 106, held 0, want 1",
            "11:00.200  fill Buy 1 @ 106, held 1",
            "12:00.000  candle 107, held 1, want 1",
        ]
    );
    assert_eq!(pf.position(&spy()), position(1));
    assert!(oms.is_empty());
}

#[test]
fn an_exit_waits_too() {
    let (trace, _, pf) = run_sessions(&DATA, &[10], &[1, 1, 0, 0, 0], 0);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 1",
            "01:00.000  send Market Buy 1",
            "01:00.200  ack",
            "02:00.000  candle 101, held 0, want 1",
            "02:00.200  fill Buy 1 @ 101, held 1",
            "10:00.000  market closed",
            "10:00.000  candle 105, held 1, want 0",
            "11:00.000  candle 106, held 1, want 0",
            "11:00.000  market open",
            "11:00.000  send Market Sell 1",
            "11:00.200  ack",
            "12:00.000  candle 107, held 1, want 0",
            "12:00.200  fill Sell 1 @ 107, held 0",
        ]
    );
    assert_eq!(pf.position(&spy()), position(0));
}

/// The first candle says no: nothing was sent overnight, so there is nothing to undo.
#[test]
fn an_entry_no_longer_wanted_on_the_first_candle_never_goes_out() {
    let (trace, oms, pf) = run_sessions(&DATA, &[2], &[0, 1, 0, 0, 0], 0);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 0",
            "02:00.000  market closed",
            "02:00.000  candle 101, held 0, want 1",
            "10:00.000  candle 105, held 0, want 0",
            "10:00.000  market open",
            "11:00.000  candle 106, held 0, want 0",
            "12:00.000  candle 107, held 0, want 0",
        ]
    );
    assert!(oms.is_empty());
    assert!(pf.fills().is_empty());
}
