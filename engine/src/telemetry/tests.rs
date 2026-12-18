use std::{
    io,
    sync::{Arc, Mutex},
};

use jiff::Timestamp;
use oms::EXEC_TARGET;
use tracing_subscriber::{layer::SubscriberExt, registry};

use super::{SimClock, diag_layer, exec_layer};

/// A log file in memory.
#[derive(Clone, Default)]
struct Buf(Arc<Mutex<Vec<u8>>>);

impl io::Write for Buf {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0
            .lock()
            .expect("not poisoned")
            .extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Buf {
    fn lines(&self) -> Vec<String> {
        let bytes = self.0.lock().expect("not poisoned");
        String::from_utf8(bytes.clone())
            .expect("UTF-8")
            .lines()
            .map(str::to_string)
            .collect()
    }
}

/// Runs `log` with the exec and diag logs going to memory; returns their lines.
fn logged(clock: &SimClock, log: impl FnOnce()) -> (Vec<String>, Vec<String>) {
    let (exec, diag) = (Buf::default(), Buf::default());
    let (to_exec, to_diag) = (exec.clone(), diag.clone());
    let subscriber = registry()
        .with(exec_layer(clock.clone(), move || to_exec.clone()))
        .with(diag_layer(clock.clone(), move || to_diag.clone()));
    tracing::subscriber::with_default(subscriber, log);
    (exec.lines(), diag.lines())
}

fn ts(time: &str) -> Timestamp {
    time.parse().expect("a valid time")
}

fn nanos(time: &str) -> i64 {
    i64::try_from(ts(time).as_nanosecond()).expect("in range")
}

#[test]
fn a_backtest_stamps_lines_with_the_event_and_the_last_candle() {
    let clock = SimClock::new();
    let (exec, diag) = logged(&clock, || {
        clock.set(nanos("2026-12-09T19:00:00Z"));
        tracing::info!(target: EXEC_TARGET, "no candle yet");
        tracing::warn!("no candle yet");

        clock.set(nanos("2026-12-09T19:04:00Z"));
        clock.set_md(ts("2026-12-09T19:04:00Z")..ts("2026-12-09T19:05:00Z"));
        tracing::info!(target: EXEC_TARGET, "send market order");
        clock.set(nanos("2026-12-09T19:04:01Z"));
        tracing::warn!(target: EXEC_TARGET, reason = "closed", "reject");
        tracing::warn!("feed error");
    });

    assert_eq!(
        exec,
        [
            r#"{"timestamp":"2026-12-09T19:00:00Z","level":"INFO","fields":{"message":"no candle yet"},"target":"exec"}"#,
            r#"{"timestamp":"2026-12-09T19:04:00Z","md":"2026-12-09T19:04:00Z/2026-12-09T19:05:00Z","level":"INFO","fields":{"message":"send market order"},"target":"exec"}"#,
            r#"{"timestamp":"2026-12-09T19:04:01Z","md":"2026-12-09T19:04:00Z/2026-12-09T19:05:00Z","level":"WARN","fields":{"message":"reject","reason":"closed"},"target":"exec"}"#,
        ]
    );
    assert_eq!(
        diag,
        [
            "2026-12-09T19:00:00Z  WARN no candle yet",
            "2026-12-09T19:04:01Z md=2026-12-09T19:04:00Z/2026-12-09T19:05:00Z  WARN feed error",
        ]
    );
}

#[test]
fn a_live_run_stamps_lines_with_the_wall_clock() {
    let clock = SimClock::wall();
    let before = Timestamp::now();
    let (exec, diag) = logged(&clock, || {
        clock.set(nanos("2026-12-09T19:04:00Z"));
        clock.set_md(ts("2026-12-09T19:04:00Z")..ts("2026-12-09T19:05:00Z"));
        tracing::warn!(target: EXEC_TARGET, "reject");
        tracing::warn!("feed error");
    });
    let after = Timestamp::now();

    let json: serde_json::Value = serde_json::from_str(&exec[0]).expect("a JSON line");
    let stamped = ts(json["timestamp"].as_str().expect("a string"));
    assert!(before <= stamped && stamped <= after, "{}", exec[0]);
    assert_eq!(json["md"], "2026-12-09T19:04:00Z/2026-12-09T19:05:00Z");

    let (time, rest) = diag[0].split_once(' ').expect("a time first");
    let stamped = ts(time);
    assert!(before <= stamped && stamped <= after, "{}", diag[0]);
    assert_eq!(
        rest,
        "md=2026-12-09T19:04:00Z/2026-12-09T19:05:00Z  WARN feed error"
    );
}
