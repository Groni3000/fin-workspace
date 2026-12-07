//! Error lines, sent to a Telegram chat, so whoever runs a bot hears about trouble without
//! watching its logs.

use std::fmt::{self, Debug, Write as _};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
use std::time::{Duration, Instant};

use tracing::field::{Field, Visit};
use tracing::{Event, Level, Subscriber};
use tracing_subscriber::layer::{Context, Layer};

use crate::orders::BoxError;

/// The target of a line sent whatever its level, like a feed being back.
pub const NOTIFY_TARGET: &str = "notification";

/// Telegram's limit on a message is 4096 characters; this leaves room for the last line.
const MAX_TEXT: usize = 3900;
/// Lines waiting to be sent at most; the ones after are counted, not kept.
const WAITING_AT_MOST: usize = 1000;
/// Telegram takes about one message a second per chat.
const PACE: Duration = Duration::from_secs(1);

/// A bot writing to one chat.
pub struct Telegram {
    client: reqwest::blocking::Client,
    /// Holds the token.
    url: String,
    chat_id: i64,
}

impl Debug for Telegram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Telegram")
            .field("url", &"[REDACTED]")
            .field("chat_id", &self.chat_id)
            .finish()
    }
}

impl Telegram {
    pub fn new(token: &str, chat_id: i64) -> Result<Self, BoxError> {
        Self::at("https://api.telegram.org", token, chat_id)
    }

    /// The Bot API at `base` instead of Telegram's address.
    pub fn at(base: &str, token: &str, chat_id: i64) -> Result<Self, BoxError> {
        let client = reqwest::blocking::Client::builder()
            .timeout(Duration::from_secs(10))
            .build()?;
        Ok(Self {
            client,
            url: format!("{base}/bot{token}/sendMessage"),
            chat_id,
        })
    }

    /// Sends `text` as one plain message. An error never holds the token.
    pub fn send(&self, text: &str) -> Result<(), BoxError> {
        let body = serde_json::json!({ "chat_id": self.chat_id, "text": text });
        let response = self
            .client
            .post(&self.url)
            .json(&body)
            .send()
            .map_err(reqwest::Error::without_url)?;
        let status = response.status();
        if status.is_success() {
            return Ok(());
        }
        let answer = response.text().unwrap_or_default();
        Err(format!("Telegram answered {status}: {answer}").into())
    }
}

/// A [`Layer`] that hands every ERROR line, and every line for [`NOTIFY_TARGET`], to a thread sending them to Telegram, under the bot's
/// name. Each line starts with who logged it: the last part of its module, as `[rms]`. Lines that come while one message goes out wait and go together in the next, one
/// message a second at most. Past 1000 waiting, lines are counted and the count is sent instead.
pub struct Notifier {
    lines: SyncSender<String>,
    counts: Arc<Counts>,
}

/// Waits for the lines given so far to go out.
#[derive(Clone)]
pub struct Flush(Arc<Counts>);

#[derive(Default)]
struct Counts {
    /// Given and not yet sent (or failed to send).
    waiting: AtomicUsize,
    /// Not kept since the last message.
    dropped: AtomicUsize,
}

/// Starts the thread sending to `telegram`; `name` heads every message.
pub fn start(name: String, telegram: Telegram) -> (Notifier, Flush) {
    let (lines, waiting) = sync_channel(WAITING_AT_MOST);
    let counts = Arc::new(Counts::default());
    let theirs = Arc::clone(&counts);
    std::thread::spawn(move || send_all(&name, &telegram, &waiting, &theirs));
    (
        Notifier {
            lines,
            counts: Arc::clone(&counts),
        },
        Flush(counts),
    )
}

impl Flush {
    /// Waits until every line given so far has been sent or failed to, `at_most` long. False if
    /// some still wait.
    pub fn wait(&self, at_most: Duration) -> bool {
        let started = Instant::now();
        while self.0.waiting.load(Ordering::Acquire) > 0 {
            if started.elapsed() >= at_most {
                return false;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        true
    }

    /// From now on a panic is logged as an error, and waits up to `at_most` for the lines to go
    /// out, before the usual panic message.
    pub fn on_panic(&self, at_most: Duration) {
        let flush = self.clone();
        let usual = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            panic::log(info);
            flush.wait(at_most);
            usual(info);
        }));
    }
}

impl<S: Subscriber> Layer<S> for Notifier {
    fn on_event(&self, event: &Event<'_>, _: Context<'_, S>) {
        let meta = event.metadata();
        if *meta.level() != Level::ERROR && meta.target() != NOTIFY_TARGET {
            return;
        }
        let mut line = Line::default();
        event.record(&mut line);
        let module = meta.module_path().unwrap_or_default();
        line.who = module.rsplit("::").next().unwrap_or_default().to_string();
        // Counted first: the thread may send it before `try_send` returns.
        self.counts.waiting.fetch_add(1, Ordering::AcqRel);
        if self.lines.try_send(line.text()).is_err() {
            self.counts.waiting.fetch_sub(1, Ordering::AcqRel);
            self.counts.dropped.fetch_add(1, Ordering::Relaxed);
        }
    }
}

fn send_all(name: &str, telegram: &Telegram, lines: &Receiver<String>, counts: &Counts) {
    let mut last_sent: Option<Instant> = None;
    while let Ok(first) = lines.recv() {
        if let Some(last_sent) = last_sent {
            std::thread::sleep(PACE.saturating_sub(last_sent.elapsed()));
        }
        let mut batch = vec![first];
        batch.extend(lines.try_iter());
        let dropped = counts.dropped.swap(0, Ordering::Relaxed);
        if let Err(e) = telegram.send(&message(name, &batch, dropped)) {
            tracing::warn!(error = %e, lines = batch.len(), "error lines not sent to Telegram");
        }
        last_sent = Some(Instant::now());
        counts.waiting.fetch_sub(batch.len(), Ordering::AcqRel);
    }
}

/// `name`, then the lines, as many as fit; then how many didn't, and how many weren't kept.
fn message(name: &str, lines: &[String], dropped: usize) -> String {
    let mut text = name.to_string();
    let mut shown = 0;
    for line in lines {
        if text.chars().count() + 1 + line.chars().count() > MAX_TEXT {
            break;
        }
        text.push('\n');
        text.push_str(line);
        shown += 1;
    }
    let more = lines.len() - shown + dropped;
    if more > 0 {
        let _ = write!(text, "\n… and {more} more");
    }
    text
}

/// Its own module, so the line says `[panic]`.
mod panic {
    pub(super) fn log(info: &std::panic::PanicHookInfo<'_>) {
        tracing::error!("{info}");
    }
}

/// Who logged an event, its message, then its fields.
#[derive(Default)]
struct Line {
    who: String,
    message: String,
    fields: Vec<String>,
}

impl Line {
    fn text(self) -> String {
        let Self {
            who,
            message,
            fields,
        } = self;
        if fields.is_empty() {
            format!("[{who}] {message}")
        } else {
            format!("[{who}] {message} ({})", fields.join(", "))
        }
    }
}

impl Visit for Line {
    fn record_str(&mut self, field: &Field, value: &str) {
        self.record_debug(field, &format_args!("{value}"));
    }

    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        if field.name() == "message" {
            self.message = format!("{value:?}");
        } else {
            self.fields.push(format!("{}={value:?}", field.name()));
        }
    }
}
