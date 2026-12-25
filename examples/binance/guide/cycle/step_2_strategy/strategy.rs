use engine::event::Event;
use engine::strategy::{Timers, Traded};
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use oms::desired::Desired;
use oms::portfolio::Portfolio;
use tradeprim::position::Position;

use super::config::Config;

/// The strategy: what it wants, as each event comes, is decided in `on_event`.
pub struct Cycle {
    config: Config,
    /// The position it wants, by instrument: the OMS sends the orders that get there.
    desired: HashMap<Instrument, Desired>,
}

impl Cycle {
    pub fn new(config: Config) -> Self {
        Self {
            config,
            desired: HashMap::new(),
        }
    }
}

impl<R> Traded<R> for Cycle {
    fn on_event(&mut self, _: &Event<R>, _: &Portfolio, _: &mut Timers) {
        let want = Position::Flat;
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(self.config.instrument, desired);
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}
