//! A strategy that is done once it holds what it wanted: the run stops right after the fill,
//! with candles still to come.

use engine::{
    event::{Event, Kind},
    strategy::{Timers, Traded},
};
use foldhash::HashMap;
use instrid::instruments::Instrument;
use mdata::Candle;
use oms::{desired::Desired, portfolio::Portfolio, rms::NaiveRms};

use super::queue;
use crate::common::{Record, event_line, position, run_traced, spy};

#[derive(Default)]
struct BuyOnce {
    desired: HashMap<Instrument, Desired>,
    done: bool,
}

impl Traded<Record> for BuyOnce {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio, _timers: &mut Timers) {
        let what = match event.kind() {
            Kind::MarketData(candle) if self.desired.is_empty() => {
                let mut want = Desired::new();
                want.set_desired_position(position(1));
                self.desired.insert(spy(), want);
                format!("candle {}, want 1", candle.open())
            }
            Kind::MarketData(candle) => format!("candle {}", candle.open()),
            _ => event_line(event, pf),
        };
        tracing::info!(target: "trace", "{what}");
        self.done = *pf.position(&spy()) == position(1);
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn done(&self) -> bool {
        self.done
    }
}

#[test]
fn the_run_stops_once_the_strategy_is_done() {
    let mut strategy = BuyOnce::default();
    let (trace, _, pf) = run_traced(
        queue(&["100", "101", "102", "103"]),
        &mut strategy,
        &NaiveRms,
    );

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, want 1",
            "01:00.000  send Market Buy 1",
            "01:00.200  ack",
            "02:00.000  candle 101",
            "02:00.200  fill Buy 1 @ 101, held 1",
        ]
    );
    assert_eq!(pf.position(&spy()), &position(1));
}
