//! Each case of `Liveness` as a timeline: what arrives when, and the action it changes to.

use std::time::Duration;

use engine::liveness::{Action, Defaults, Limits, Liveness, OnFeed};
use jiff::Timestamp;

/// As for Binance's 1-second candles.
fn limits() -> Limits {
    Limits::parse("2s", "10s", "30s", "1m").unwrap()
}

/// `hh:mm:ss[.fff]` on a fixed day.
fn at(time: &str) -> Timestamp {
    format!("2026-12-07T{time}Z").parse().unwrap()
}

fn plus(time: Timestamp, seconds: f64) -> Timestamp {
    time + Duration::from_secs_f64(seconds)
}

enum In {
    /// A candle that closed at this time.
    Candle(Timestamp),
    /// The venue couldn't say how our orders stand.
    RefreshFailed,
    /// A sign of life that is not a candle: a ping.
    Life,
    Tick,
}

/// Plays `steps` from `start`; one line per change of action.
fn play(on: impl OnFeed, start: Timestamp, steps: Vec<(Timestamp, In)>) -> Vec<String> {
    let mut liveness = Liveness::new(on, limits(), start);
    let mut lines = Vec::new();
    for (time, input) in steps {
        let (what, changed) = match input {
            In::Candle(close) => (
                format!("candle closed {}", clock(close)),
                liveness.candle(close, time),
            ),
            In::Life => ("ping".to_string(), liveness.sign_of_life(time)),
            In::Tick => ("tick".to_string(), liveness.tick(time)),
            In::RefreshFailed => (
                "refresh failed".to_string(),
                liveness.refresh_failed("timed out", time),
            ),
        };
        if let Some(action) = changed {
            lines.push(format!("{}  {what} → {action:?}", clock(time)));
        }
    }
    lines
}

fn clock(time: Timestamp) -> String {
    time.strftime("%H:%M:%S%.3f").to_string()
}

/// Ticks every second from `from`, for `seconds`.
fn ticks(from: Timestamp, seconds: u32) -> Vec<(Timestamp, In)> {
    (1..=seconds)
        .map(|s| (plus(from, f64::from(s)), In::Tick))
        .collect()
}

#[test]
fn it_simulates_until_a_current_candle_says_it_may_trade() {
    let liveness = Liveness::new(Defaults, limits(), at("10:00:00"));
    assert_eq!(liveness.action(), &Action::Simulate);

    // 08:00–09:00, read at full speed at 10:00, then a candle 0.3 s after it closed.
    let mut steps: Vec<(Timestamp, In)> = (0..3600)
        .map(|s| {
            (
                at("10:00:00"),
                In::Candle(plus(at("08:00:01"), f64::from(s))),
            )
        })
        .collect();
    steps.push((at("10:00:01.300"), In::Candle(at("10:00:01"))));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        ["10:00:01.300  candle closed 10:00:01.000 → Trade"]
    );
}

/// Age counts from the close, so a 15-minute candle is as current as a 1-second one when it
/// comes as fast.
#[test]
fn a_candle_is_aged_from_its_close_whatever_its_length() {
    let steps = vec![
        // 10:00–10:15, 0.4 s late.
        (at("10:15:00.400"), In::Candle(at("10:15:00"))),
        // 10:15–10:30, 5 minutes late.
        (at("10:35:00"), In::Candle(at("10:30:00"))),
    ];
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:15:00.400  candle closed 10:15:00.000 → Trade",
            "10:35:00.000  candle closed 10:30:00.000 → Simulate",
        ]
    );
}

/// Once current, a candle has to be older than `behind_after` to be behind; once behind, it
/// has to be within `current_within` again.
#[test]
fn ages_between_the_two_limits_do_not_switch_back_and_forth() {
    let steps = vec![
        (at("10:00:01.300"), In::Candle(at("10:00:01"))),
        (at("10:00:07"), In::Candle(at("10:00:02"))),
        (at("10:00:14"), In::Candle(at("10:00:03"))),
        (at("10:00:15"), In::Candle(at("10:00:10"))),
        (at("10:00:15.500"), In::Candle(at("10:00:14"))),
    ];
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:00:01.300  candle closed 10:00:01.000 → Trade",
            "10:00:14.000  candle closed 10:00:03.000 → Simulate",
            "10:00:15.500  candle closed 10:00:14.000 → Trade",
        ]
    );
}

/// No candles for 10 minutes, a ping every 20 s: a quiet market. Nothing changes, and the
/// next candle decides as any other.
#[test]
fn a_quiet_market_changes_nothing() {
    let mut steps = vec![(at("10:00:01.300"), In::Candle(at("10:00:01")))];
    for s in 1..=600 {
        let time = plus(at("10:00:01.300"), f64::from(s));
        if s % 20 == 0 {
            steps.push((time, In::Life));
        }
        steps.push((time, In::Tick));
    }
    steps.push((at("10:10:02.200"), In::Candle(at("10:10:02"))));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        ["10:00:01.300  candle closed 10:00:01.000 → Trade"]
    );
}

/// No candle and no ping for 30 s: halted. A ping brings back what was done before.
#[test]
fn silence_halts_and_a_ping_brings_back_what_was_before() {
    let mut steps = vec![(at("10:00:01.300"), In::Candle(at("10:00:01")))];
    steps.extend(ticks(at("10:00:01.300"), 40));
    steps.push((at("10:00:45"), In::Life));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:00:01.300  candle closed 10:00:01.000 → Trade",
            "10:00:31.300  tick → Halt",
            "10:00:45.000  ping → Trade",
        ]
    );
}

#[test]
fn halted_while_simulating_a_ping_brings_back_simulating() {
    let mut steps = ticks(at("10:00:00"), 30);
    steps.push((at("10:00:45"), In::Life));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        ["10:00:30.000  tick → Halt", "10:00:45.000  ping → Simulate"]
    );
}

/// The first candle after a halt decides by its age, whatever was done before.
#[test]
fn a_candle_after_a_halt_decides_by_its_age() {
    let mut steps = vec![(at("10:00:01.300"), In::Candle(at("10:00:01")))];
    steps.extend(ticks(at("10:00:01.300"), 30));
    steps.push((at("10:00:50"), In::Candle(at("10:00:02"))));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:00:01.300  candle closed 10:00:01.000 → Trade",
            "10:00:31.300  tick → Halt",
            "10:00:50.000  candle closed 10:00:02.000 → Simulate",
        ]
    );
}

/// Halted for 60 s with no sign of life: the run stops, and nothing changes it after.
#[test]
fn no_sign_of_life_a_minute_into_the_halt_stops_the_run() {
    let mut steps = vec![(at("10:00:01.300"), In::Candle(at("10:00:01")))];
    steps.extend(ticks(at("10:00:01.300"), 100));
    steps.push((at("10:01:45"), In::Life));
    steps.push((at("10:01:46.200"), In::Candle(at("10:01:46"))));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:00:01.300  candle closed 10:00:01.000 → Trade",
            "10:00:31.300  tick → Halt",
            "10:01:31.300  tick → Stop(\"no sign of life for 60s into the halt\")",
        ]
    );
}

/// Halted, and the venue can't say how our orders stand: the run stops. Not halted, a failed
/// refresh changes nothing.
#[test]
fn a_failed_refresh_while_halted_stops_the_run() {
    let mut steps = vec![(at("10:00:01"), In::RefreshFailed)];
    steps.extend(ticks(at("10:00:00"), 30));
    steps.push((at("10:00:35"), In::RefreshFailed));
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        [
            "10:00:30.000  tick → Halt",
            "10:00:35.000  refresh failed → Stop(\"halted, and our orders' state is unknown: timed out\")",
        ]
    );
}

/// A venue's clock ahead of ours: the candle seems to close after it arrived. It is current.
#[test]
fn a_candle_from_a_clock_ahead_of_ours_is_current() {
    let steps = vec![(at("10:00:00.900"), In::Candle(at("10:00:01")))];
    assert_eq!(
        play(Defaults, at("10:00:00"), steps),
        ["10:00:00.900  candle closed 10:00:01.000 → Trade"]
    );
}

/// Where a quiet market means something is wrong: simulate after 15 s without a candle.
struct QuietIsWrong;

impl OnFeed for QuietIsWrong {
    fn quiet(&mut self, for_: Duration) -> Option<Action> {
        (for_ > Duration::from_secs(15)).then_some(Action::Simulate)
    }
}

#[test]
fn one_case_can_be_overridden_and_the_rest_stay_default() {
    let mut steps = vec![(at("10:00:01.300"), In::Candle(at("10:00:01")))];
    for s in 1..=20 {
        let time = plus(at("10:00:01.300"), f64::from(s));
        steps.push((time, In::Life));
        steps.push((time, In::Tick));
    }
    steps.push((at("10:00:22.200"), In::Candle(at("10:00:22"))));
    assert_eq!(
        play(QuietIsWrong, at("10:00:00"), steps),
        [
            "10:00:01.300  candle closed 10:00:01.000 → Trade",
            "10:00:17.300  tick → Simulate",
            "10:00:22.200  candle closed 10:00:22.000 → Trade",
        ]
    );
}

#[test]
fn limits_as_people_write_them() {
    let limits = Limits::parse("1s 500ms", "1m 30s", "30s", "1h").unwrap();
    assert_eq!(
        [
            limits.current_within(),
            limits.behind_after(),
            limits.silent_after(),
            limits.give_up_after(),
        ],
        [
            Duration::from_millis(1500),
            Duration::from_secs(90),
            Duration::from_secs(30),
            Duration::from_secs(3600),
        ]
    );
    assert_eq!(
        Limits::new(
            Duration::from_millis(1500),
            Duration::from_secs(90),
            Duration::from_secs(30),
            Duration::from_secs(3600)
        ),
        Ok(limits)
    );
}

#[test]
fn limits_that_cannot_be_used_are_refused() {
    let refused = [
        ("two", "10s", "30s", "1m"),
        ("2s", "-10s", "30s", "1m"),
        ("2s", "10s", "0s", "1m"),
        ("5s", "3s", "30s", "1m"),
        ("1m 30s", "1m", "30s", "1m"),
    ]
    .map(|(c, b, s, g)| Limits::parse(c, b, s, g).unwrap_err().to_string());
    assert_eq!(
        refused,
        [
            "current_within = \"two\": expected a duration like \"30s\" or \"5m\"",
            "behind_after = \"-10s\": expected a duration like \"30s\" or \"5m\"",
            "silent_after is zero",
            "behind_after = \"3s\" is shorter than current_within = \"5s\": a candle in between would switch on every candle",
            "behind_after = \"1m\" is shorter than current_within = \"1m 30s\": a candle in between would switch on every candle",
        ]
    );
}
