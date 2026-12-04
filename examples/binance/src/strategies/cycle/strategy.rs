use std::cell::Cell;
use std::rc::Rc;

use engine::event::{Event, Kind};
use engine::strategy::{Timers, Traded};
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use oms::desired::Desired;
use oms::portfolio::Portfolio;
use tradeprim::position::Position;

use super::config::Config;
use super::state::State;

/// Wants [`Config::quantity`] for [`Config::candles`] candles, then nothing for as many,
/// [`Config::cycles`] times. Done once flat after the last.
pub struct Cycle {
    config: Config,
    state: State,
    desired: HashMap<Instrument, Desired>,
    done: Rc<Cell<bool>>,
}

impl Cycle {
    pub fn new(config: Config) -> Self {
        Self {
            config,
            state: State::default(),
            desired: HashMap::new(),
            done: Rc::default(),
        }
    }

    /// Set once the last cycle is over and nothing is held: the run can end. Shared, so the
    /// queue can end the run while the loop holds the strategy.
    pub fn done(&self) -> Rc<Cell<bool>> {
        Rc::clone(&self.done)
    }
}

impl<R> Traded<R> for Cycle {
    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, _timers: &mut Timers) {
        let Kind::MarketData(_) = event.kind() else {
            return;
        };
        let Config {
            instrument,
            quantity,
            cycles,
            candles,
        } = self.config;
        let per_cycle = 2 * candles.get();
        let cycle = self.state.candles / per_cycle;
        let holding = self.state.candles % per_cycle < candles.get();
        self.state.candles += 1;
        let want = if cycle < cycles && holding {
            Position::Long(quantity)
        } else {
            Position::Flat
        };
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(instrument, desired);
        if cycle >= cycles && *pf.position(&instrument) == Position::Flat {
            self.done.set(true);
        }
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}
