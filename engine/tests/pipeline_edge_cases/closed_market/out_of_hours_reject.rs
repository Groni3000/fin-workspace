//! The market closes when nobody expected it (a holiday, an early close): the first to say so is
//! the venue, with a reject. The queue passes that on as a closed market, so the wait after the
//! reject ends without another order, and the next one goes out after the next candle.

use super::run_sessions;
use crate::common::{position, spy};

#[test]
fn one_reject_and_no_retry_until_the_next_candle() {
    let data = [(1, "100"), (2, "101"), (10, "105"), (11, "106")];
    let (trace, _, pf) = run_sessions(&data, &[], &[0, 1, 1, 1], 1);

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, held 0, want 0",
            "02:00.000  candle 101, held 0, want 1",
            "02:00.000  send Market Buy 1",
            "02:00.100  WARN reject",
            "02:00.100  WARN no new order for 1s",
            "02:00.100  reject",
            "02:00.100  StartTimer(Backoff, 1s)",
            "02:00.100  market closed",
            // The wait is over at 02:01.100, and nothing goes out.
            "10:00.000  candle 105, held 0, want 1",
            "10:00.000  market open",
            "10:00.000  send Market Buy 1",
            "10:00.200  ack",
            "11:00.000  candle 106, held 0, want 1",
            "11:00.200  fill Buy 1 @ 106, held 1",
        ]
    );
    assert_eq!(pf.position(&spy()), position(1));
}
