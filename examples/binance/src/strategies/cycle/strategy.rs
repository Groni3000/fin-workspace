use std::cell::Cell;
use std::rc::Rc;

use engine::event::{Event, Kind};
use engine::strategy::{Timers, Traded};
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use oms::desired::Desired;
use oms::portfolio::Portfolio;
use oms::protocol::Timer;
use tradeprim::position::Position;

use super::config::Config;
use super::state::State;

/// Wants [`Config::quantity`] for [`Config::phase`], then nothing for as long, [`Config::cycles`]
/// times. The first phase begins with the first event. Done once flat after the last.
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

/// The timer that ends a phase.
const PHASE_OVER: u32 = 0;

impl<R> Traded<R> for Cycle {
    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers) {
        let Config {
            instrument,
            quantity,
            cycles,
            phase,
        } = self.config;
        let begins = !self.state.started;
        let over = matches!(event.kind(), Kind::Timer(Timer::Strategy(PHASE_OVER)));
        self.state.started = true;
        if over {
            self.state.phases += 1;
        }
        let all_over = self.state.phases >= 2 * cycles;
        if (begins || over) && !all_over {
            timers.start(PHASE_OVER, phase);
        }
        let want = if !all_over && self.state.phases.is_multiple_of(2) {
            Position::Long(quantity)
        } else {
            Position::Flat
        };
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(instrument, desired);
        if all_over && *pf.position(&instrument) == Position::Flat {
            self.done.set(true);
        }
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}
