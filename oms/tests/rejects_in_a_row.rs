//! The third reject in a row on an instrument is an error, once until an order goes through.
//! The only test in this file: `tracing` can miss a line that another test's thread reaches with
//! no subscriber.

use std::sync::{Arc, Mutex};

use foldhash::HashMap;
use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use jiff::Timestamp;
use oms::{
    desired::Desired,
    fill::Fill,
    manager::Oms,
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Request, RequestSink},
    rms::NaiveRms,
};
use tracing::field::{Field, Visit};
use tracing::{Event, Level, Subscriber};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tradeprim::{
    currency::Currency,
    position::{NonZeroQuantity, Position},
    price::Price,
    quantity::Quantity,
};

#[derive(Default)]
struct Sent(Vec<Request>);

impl RequestSink for Sent {
    fn submit(&mut self, req: Request) {
        self.0.push(req);
    }
}

/// The ERROR lines, as `message (instrument)`.
#[derive(Clone, Default)]
struct Errors(Arc<Mutex<Vec<String>>>);

impl<S: Subscriber> Layer<S> for Errors {
    fn on_event(&self, event: &Event<'_>, _: Context<'_, S>) {
        if *event.metadata().level() == Level::ERROR {
            let mut line = Line::default();
            event.record(&mut line);
            let text = format!("{} ({})", line.message, line.instrument);
            self.0.lock().unwrap().push(text);
        }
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

fn spy() -> Instrument {
    Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).unwrap(),
        Asset::new("USD", AssetClass::Currency).unwrap(),
        Mic::arcx(),
        Currency::usd().into(),
    ))
}

fn lots(n: &str) -> NonZeroQuantity {
    Quantity::from_str_unchecked(n).non_zero().unwrap()
}

/// Sends what `want` asks for, and answers the order the OMS sends: `Ok` fills it, `Err` rejects
/// it with that reason; then lets the wait after a reject end.
fn round(oms: &mut Oms, pf: &mut Portfolio, want: &str, answer: Result<(), &str>) {
    let mut desired = Desired::new();
    desired.set_desired_position(Position::Long(lots(want)));
    let desired = HashMap::from_iter([(spy(), desired)]);
    let mut sent = Sent::default();
    oms.reconcile(&desired, pf, &NaiveRms, &mut sent);
    let Some(Request::SendOrder(order)) = sent.0.first() else {
        panic!("no order: {:?}", sent.0)
    };
    let id = order.order_id();
    match answer {
        Ok(()) => {
            oms.on_exec(&ExecEvent::Ack(id), pf);
            let fill = Fill::new(
                id,
                Timestamp::UNIX_EPOCH,
                spy(),
                order.side(),
                order.quantity(),
                Price::from_str_unchecked("100"),
            );
            oms.on_exec(&ExecEvent::Fill(fill), pf);
        }
        Err(why) => {
            oms.on_exec(&ExecEvent::Reject(id, RejectReason::Venue(why.into())), pf);
            oms.reconcile(&desired, pf, &NaiveRms, &mut Sent::default());
            oms.on_backoff_over(&spy());
        }
    }
}

#[test]
fn the_third_reject_in_a_row_is_an_error_once_until_an_order_goes_through() {
    let errors = Errors::default();
    let subscriber = tracing_subscriber::registry().with(errors.clone());
    let (mut oms, mut pf) = (Oms::default(), Portfolio::new());
    let taken = |errors: &Errors| std::mem::take(&mut *errors.0.lock().unwrap());
    tracing::subscriber::with_default(subscriber, || {
        round(&mut oms, &mut pf, "1", Err("no balance"));
        round(&mut oms, &mut pf, "1", Err("no balance"));
        assert!(taken(&errors).is_empty());
        round(&mut oms, &mut pf, "1", Err("insufficient balance"));
        assert_eq!(
            taken(&errors),
            [
                "3 rejects in a row, the last: insufficient balance (Stock:Equity|SPY/Currency|USD@ARCX(USD))"
            ]
        );
        for _ in 0..3 {
            round(&mut oms, &mut pf, "1", Err("no balance"));
        }
        assert!(taken(&errors).is_empty());

        // Through: counted from one again.
        round(&mut oms, &mut pf, "1", Ok(()));
        round(&mut oms, &mut pf, "2", Err("no balance"));
        round(&mut oms, &mut pf, "2", Err("no balance"));
        assert!(taken(&errors).is_empty());
        round(&mut oms, &mut pf, "2", Err("no balance"));
        assert_eq!(taken(&errors).len(), 1);
    });
}
