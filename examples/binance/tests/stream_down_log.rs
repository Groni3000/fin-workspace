//! What the executor logs as the user data stream goes down and comes back. In its own test
//! binary: see `log_lines`.

mod log_lines;

use std::time::Duration;

use binance_example::executor::{Executor, Out};
use binance_example::user_feed::UserEvent;

#[test]
fn the_user_data_stream_down_is_an_error_and_back_is_for_the_notifications() {
    let mut executor = Executor::new();
    let mut out = Out::default();
    let lines = log_lines::with_targets(|| {
        let blind = Duration::from_millis(34_500);
        executor.on_user(UserEvent::Down { blind }, &mut out);
        let after = Duration::from_millis(41_200);
        executor.on_user(UserEvent::Back { after }, &mut out);
    });
    assert_eq!(
        lines,
        [
            "ERROR binance_example::executor: user data stream down: not subscribed for 34s, orders refused meanwhile",
            "INFO notification: user data stream back after 41s",
        ]
    );
}
