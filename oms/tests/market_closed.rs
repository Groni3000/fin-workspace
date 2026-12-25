//! The close and the open of a market are logged. Nothing for a market that was already so.
//! The only test in this file: `tracing` can miss a line that another test's thread reaches with
//! no subscriber.

use std::sync::{Arc, Mutex};

use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use oms::manager::Oms;
use tracing::field::{Field, Visit};
use tracing::{Event, Subscriber};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tradeprim::currency::Currency;

/// Every line, as `LEVEL message (instrument)`.
#[derive(Clone, Default)]
struct Lines(Arc<Mutex<Vec<String>>>);

impl<S: Subscriber> Layer<S> for Lines {
    fn on_event(&self, event: &Event<'_>, _: Context<'_, S>) {
        let mut line = Line::default();
        event.record(&mut line);
        let level = event.metadata().level();
        let text = format!("{level} {} ({})", line.message, line.instrument);
        self.0.lock().unwrap().push(text);
    }
}

#[derive(Default)]
struct Line {
    message: String,
    instrument: String,
}

impl Visit for Line {
    fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
        match field.name() {
            "message" => self.message = format!("{value:?}"),
            "instrument" => self.instrument = format!("{value:?}"),
            _ => {}
        }
    }
}

#[test]
fn the_close_and_the_open_are_logged_once_each() {
    let spy = Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).unwrap(),
        Asset::new("USD", AssetClass::Currency).unwrap(),
        Mic::arcx(),
        Currency::usd().into(),
    ));
    let mut oms = Oms::default();

    let lines = Lines::default();
    let subscriber = tracing_subscriber::registry().with(lines.clone());
    tracing::subscriber::with_default(subscriber, || {
        oms.on_market_open(&spy);
        for _ in 0..2 {
            oms.on_market_closed(&spy);
            oms.on_market_closed(&spy);
            oms.on_market_open(&spy);
        }
    });

    let one_night = [
        "INFO market closed: no new orders (Stock:Equity|SPY/Currency|USD@ARCX(USD))",
        "INFO market open: orders may go out (Stock:Equity|SPY/Currency|USD@ARCX(USD))",
    ];
    assert_eq!(*lines.0.lock().unwrap(), [one_night, one_night].concat());
}
