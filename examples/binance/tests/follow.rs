//! Following a recording as `record` writes it: what's in it at once, then each line written
//! after.

mod common;

use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::sync::mpsc::{Receiver, channel};
use std::thread::JoinHandle;

use binance_example::feed::FeedEvent;
use binance_example::follow;
use common::{A_WHILE, SOON, Temp, candle_at, trade_at};
use mdata::HasTimestamp;
use tokio::runtime::Runtime;
use tokio::sync::oneshot;

/// A line as `record` writes it.
fn line(kind: &str, payload: &str) -> String {
    format!("1795657567024000000\t{kind}\t{payload}\n")
}

fn message(payload: &str) -> String {
    line("message", payload)
}

fn append(path: &Path, text: &str) {
    let mut file = OpenOptions::new().append(true).open(path).unwrap();
    file.write_all(text.as_bytes()).unwrap();
}

/// The follower on a thread of its own, until dropped.
struct Following {
    events: Receiver<FeedEvent>,
    stop: Option<oneshot::Sender<()>>,
    thread: Option<JoinHandle<()>>,
}

impl Following {
    fn start(path: &Path) -> Self {
        let file = File::open(path).unwrap();
        let (tx, events) = channel();
        let (stop, stopped) = oneshot::channel::<()>();
        let thread = std::thread::spawn(move || {
            Runtime::new()
                .unwrap()
                .block_on(follow::run(file, &tx, async {
                    let _ = stopped.await;
                }));
        });
        Self {
            events,
            stop: Some(stop),
            thread: Some(thread),
        }
    }

    /// The next event, said short.
    fn next(&self) -> String {
        let event = self.events.recv_timeout(SOON).expect("an event in time");
        match event {
            FeedEvent::Kline(k) => {
                format!("candle {}", k.candle.timestamp().strftime("%H:%M:%S"))
            }
            FeedEvent::Ping => "ping".to_string(),
            FeedEvent::Gap(gap) => format!(
                "gap {} … {}",
                gap.from.strftime("%H:%M:%S"),
                gap.until.strftime("%H:%M:%S")
            ),
            FeedEvent::Invalid { raw, .. } => format!("invalid {raw}"),
            other => format!("{other:?}"),
        }
    }

    fn assert_nothing(&self) {
        let next = self.events.recv_timeout(A_WHILE);
        assert!(next.is_err(), "unexpected {next:?}");
    }
}

impl Drop for Following {
    fn drop(&mut self) {
        let _ = self.stop.take().unwrap().send(());
        self.thread.take().unwrap().join().unwrap();
    }
}

/// What the file holds comes at once, as the live feed would send it: candles (a repeat
/// dropped, a gap reported before the candle after it), pings, a message that doesn't parse;
/// the connection's other lines skipped. Then each line written after, as it comes.
#[test]
fn what_the_file_holds_comes_at_once_then_each_line_written_after() {
    let temp = Temp::new("follow-at-once");
    let path = temp.file("demo-BTCUSDT-kline_1s-1795657565.tsv");
    let lines = [
        line("open", ""),
        message(r#"{"result":null,"id":"1"}"#),
        message(&candle_at(0)),
        line("ping", ""),
        message(&trade_at(1)),
        message(&trade_at(1)),
        message(&trade_at(3)),
        line("pong", ""),
        message("not json"),
    ];
    std::fs::write(&path, lines.concat()).unwrap();
    let following = Following::start(&path);
    let events: Vec<String> = (0..6).map(|_| following.next()).collect();
    assert_eq!(
        events,
        [
            "candle 01:46:05",
            "ping",
            "candle 01:46:06",
            "gap 01:46:07 … 01:46:08",
            "candle 01:46:08",
            "invalid not json",
        ]
    );
    following.assert_nothing();

    append(&path, &message(&trade_at(4)));
    assert_eq!(following.next(), "candle 01:46:09");
}

/// A line half written waits for its end; one that isn't `time<TAB>kind<TAB>payload` is
/// skipped.
#[test]
fn a_line_comes_once_it_ends() {
    let temp = Temp::new("follow-half");
    let path = temp.file("demo-BTCUSDT-kline_1s-1795657565.tsv");
    let whole = message(&trade_at(0));
    let (first, rest) = whole.split_at(40);
    std::fs::write(&path, format!("not a recording line\n{first}")).unwrap();
    let following = Following::start(&path);
    following.assert_nothing();

    append(&path, rest);
    assert_eq!(following.next(), "candle 01:46:05");
}

/// An empty file: nothing, and no end; the first line written comes.
#[test]
fn an_empty_file_waits_for_its_first_line() {
    let temp = Temp::new("follow-empty");
    let path = temp.file("demo-BTCUSDT-kline_1s-1795657565.tsv");
    std::fs::write(&path, "").unwrap();
    let following = Following::start(&path);
    following.assert_nothing();
    append(&path, &line("ping", ""));
    assert_eq!(following.next(), "ping");
}
