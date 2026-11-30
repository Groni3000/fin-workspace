//! What `BinanceRms` logs. In its own test binary: `tracing` caches per call site whether anyone
//! listens, and a test on another thread reaching the same call site with no subscriber can make
//! this one miss lines.

use std::fmt::Debug;
use std::sync::{Arc, Mutex};

use binance_example::instruments;
use binance_example::rms::BinanceRms;
use oms::portfolio::Portfolio;
use oms::rms::{NaiveRms, Rms};
use tracing::field::{Field, Visit};
use tracing::{Event, Subscriber};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tradeprim::position::{NonZeroQuantity, Position};

/// Each log line's level and message, without its other fields.
#[derive(Clone, Default)]
struct Lines(Arc<Mutex<Vec<String>>>);

impl<S: Subscriber> Layer<S> for Lines {
    fn on_event(&self, event: &Event<'_>, _ctx: Context<'_, S>) {
        let mut message = Message::default();
        event.record(&mut message);
        let line = format!("{} {}", event.metadata().level(), message.0);
        self.0.lock().expect("not poisoned").push(line);
    }
}

#[derive(Default)]
struct Message(String);

impl Visit for Message {
    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        if field.name() == "message" {
            self.0 = format!("{value:?}");
        }
    }
}

fn qty(q: &str) -> NonZeroQuantity {
    NonZeroQuantity::new(q.parse().unwrap()).unwrap()
}

/// Logged as it starts and as it stops, not on every event: the OMS asks on each one.
#[test]
fn a_short_wish_is_logged_as_it_starts_and_stops() {
    let rms = BinanceRms::new(NaiveRms, instruments::all().to_vec());
    let btc = instruments::btc_usdt().instrument;
    let lines = Lines::default();
    let subscriber = tracing_subscriber::registry().with(lines.clone());
    tracing::subscriber::with_default(subscriber, || {
        for want in [
            Position::Short(qty("0.001")),
            Position::Short(qty("0.002")),
            Position::Short(qty("0.001")),
            Position::Flat,
            Position::Long(qty("0.0001")),
            Position::Short(qty("0.001")),
        ] {
            rms.clamp_position(&btc, want, &Portfolio::new());
        }
    });
    assert_eq!(
        *lines.0.lock().unwrap(),
        [
            "WARN short wanted on spot, kept at zero",
            "INFO no longer wants short",
            "WARN short wanted on spot, kept at zero",
        ]
    );
}
