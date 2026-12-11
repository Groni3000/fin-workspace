//! Candles from a recording that may still be growing: the file the `record` bin writes.
//!
//! [`run`] reads it from the first line as fast as it can, then waits for each line written
//! after it, as `tail -f` does. The lines become what the live feed sends ([`FeedEvent`]):
//! candles (a gap reported before the candle after it, repeats dropped, as [`feed::run`] does),
//! pings, and messages that don't parse. A candle's time of receipt in the file is not used: it
//! is handed out now, and is as late as it is now.
//!
//! It never ends by itself: once the file stops growing, only the silence says so.
//!
//! [`feed::run`]: crate::feed::run

use std::fs::File;
use std::future::Future;
use std::io::{BufRead, BufReader};
use std::pin::pin;
use std::sync::mpsc::Sender;
use std::time::Duration;

use jiff::SignedDuration;
use mdata::HasTimestamp;
use tokio::time::sleep;

use crate::feed::FeedEvent;
use crate::gap::{GapTracker, Seen};
use crate::kline::{self, Message};

/// How often the end of the file is checked for new lines.
pub const POLL: Duration = Duration::from_millis(50);

/// Lines read before the other tasks of the thread get their turn.
const BATCH: usize = 1000;

/// Sends what `file` holds, and what is written to it after, until `stop` completes or `events`
/// is closed. A last line not yet ended waits for its end.
pub async fn run<T: From<FeedEvent>>(
    file: File,
    events: &Sender<T>,
    stop: impl Future<Output = ()>,
) {
    let mut stop = pin!(stop);
    let mut reader = BufReader::new(file);
    let mut tracker = GapTracker::new(SignedDuration::from_secs(1));
    let mut line = String::new();
    let mut n = 0;
    loop {
        let mut read = 0;
        let at_end = loop {
            match reader.read_line(&mut line) {
                Ok(0) => break true,
                Ok(_) if !line.ends_with('\n') => break true,
                Ok(_) => {
                    n += 1;
                    if on_line(&line, n, &mut tracker, events).is_err() {
                        return;
                    }
                    line.clear();
                    read += 1;
                    if read == BATCH {
                        break false;
                    }
                }
                Err(e) => {
                    tracing::error!("reading the recording after line {n}: {e}");
                    line.clear();
                    break true;
                }
            }
        };
        tokio::select! {
            () = &mut stop => return,
            () = sleep(POLL), if at_end => {}
            () = tokio::task::yield_now(), if !at_end => {}
        }
    }
}

/// Line `n`, ended: what it says goes to `events`. `Err`: `events` is closed.
fn on_line<T: From<FeedEvent>>(
    line: &str,
    n: usize,
    tracker: &mut GapTracker,
    events: &Sender<T>,
) -> Result<(), ()> {
    let mut fields = line.trim_end_matches(['\n', '\r']).splitn(3, '\t');
    let (Some(_received), Some(kind), Some(payload)) =
        (fields.next(), fields.next(), fields.next())
    else {
        tracing::warn!("recording line {n}: not `time<TAB>kind<TAB>payload`, skipped");
        return Ok(());
    };
    let event = match kind {
        "ping" => FeedEvent::Ping,
        "message" => match kline::parse(payload, crate::instruments::symbols()) {
            Ok(Message::Kline(k)) => match tracker.see(k.candle.timestamp()) {
                Seen::Next => FeedEvent::Kline(k),
                Seen::AfterGap(gap) => {
                    send(events, FeedEvent::Gap(gap))?;
                    FeedEvent::Kline(k)
                }
                Seen::Repeat => return Ok(()),
            },
            Ok(Message::Reply { .. }) => return Ok(()),
            Err(error) => FeedEvent::Invalid {
                raw: payload.to_string(),
                error,
            },
        },
        _ => return Ok(()),
    };
    send(events, event)
}

fn send<T: From<FeedEvent>>(events: &Sender<T>, event: FeedEvent) -> Result<(), ()> {
    events.send(event.into()).map_err(|_| ())
}
