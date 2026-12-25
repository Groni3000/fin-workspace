//! The log lines a closure writes, as `LEVEL message`, or with their fields after.
//!
//! `tracing` caches per call site whether anyone listens: a test on another thread reaching the
//! same call site with no subscriber can make this miss lines. A test file that checks a line
//! must have no other test reaching it, or have every test call [`listen_everywhere`] first.

// Each test file uses part of it.
#![allow(dead_code)]

use std::fmt::Debug;
use std::sync::{Arc, Mutex, OnceLock};

use tracing::field::{Field, Visit};
use tracing::{Event, Subscriber};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};

pub fn lines(f: impl FnOnce()) -> Vec<String> {
    captured(f, false, false)
}

/// As `LEVEL message (name=value, …)`.
pub fn with_fields(f: impl FnOnce()) -> Vec<String> {
    captured(f, true, false)
}

/// As `LEVEL target: message`.
pub fn with_targets(f: impl FnOnce()) -> Vec<String> {
    captured(f, false, true)
}

/// Installs, once, a subscriber for every thread that listens to every call site and keeps
/// nothing: no call site is then cached as unheard, and a capture misses no line. Called first
/// by each test of a file, before anything logs.
pub fn listen_everywhere() {
    static INSTALLED: OnceLock<()> = OnceLock::new();
    INSTALLED.get_or_init(|| {
        tracing::subscriber::set_global_default(tracing_subscriber::registry())
            .expect("no other global subscriber");
    });
}

fn captured(f: impl FnOnce(), fields: bool, targets: bool) -> Vec<String> {
    let lines = Lines {
        fields,
        targets,
        ..Lines::default()
    };
    let subscriber = tracing_subscriber::registry().with(lines.clone());
    tracing::subscriber::with_default(subscriber, f);
    lines.lines.lock().expect("not poisoned").clone()
}

#[derive(Clone, Default)]
struct Lines {
    lines: Arc<Mutex<Vec<String>>>,
    fields: bool,
    targets: bool,
}

impl<S: Subscriber> Layer<S> for Lines {
    fn on_event(&self, event: &Event<'_>, _ctx: Context<'_, S>) {
        let mut message = Message::default();
        event.record(&mut message);
        let meta = event.metadata();
        let mut line = if self.targets {
            format!("{} {}: {}", meta.level(), meta.target(), message.text)
        } else {
            format!("{} {}", meta.level(), message.text)
        };
        if self.fields && !message.fields.is_empty() {
            line = format!("{line} ({})", message.fields.join(", "));
        }
        self.lines.lock().expect("not poisoned").push(line);
    }
}

#[derive(Default)]
struct Message {
    text: String,
    fields: Vec<String>,
}

impl Visit for Message {
    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        if field.name() == "message" {
            self.text = format!("{value:?}");
        } else {
            self.fields.push(format!("{}={value:?}", field.name()));
        }
    }
}
