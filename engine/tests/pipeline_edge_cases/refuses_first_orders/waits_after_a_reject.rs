//! A refused order isn't sent again at once: the OMS waits 1 s, then 2 s after the next refusal
//! in a row, while the strategy still wants it.

use super::run_refused;
use crate::common::{position, spy};

#[test]
fn a_refused_order_goes_out_again_after_a_wait_that_doubles() {
    let (trace, _, pf) = run_refused(&["100", "101", "102"], &[1, 1, 1], 2);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 1",
            "01:00.000  send Market Buy 1",
            "01:00.100  WARN reject",
            "01:00.100  WARN no new order for 1s",
            "01:00.100  reject",
            "01:00.100  StartTimer(Backoff, 1s)",
            "01:01.100  send Market Buy 1",
            "01:01.200  WARN reject",
            "01:01.200  WARN no new order for 2s",
            "01:01.200  reject",
            "01:01.200  StartTimer(Backoff, 2s)",
            "01:03.200  send Market Buy 1",
            "01:03.400  ack",
            "02:00.000  candle 101, held 0, want 1",
            "02:00.200  fill Buy 1 @ 101, held 1",
            "03:00.000  candle 102, held 1, want 1",
        ]
    );
    assert_eq!(pf.position(&spy()), &position(1));
}
