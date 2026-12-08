use engine::event::Event;
use engine::event::Kind;
use engine::strategy::{Timers, Traded};
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use oms::desired::Desired;
use oms::portfolio::Portfolio;
use oms::protocol::Timer;
use tradeprim::position::Position;

use super::config::Config;
use super::state::State;

/// The strategy: what it wants, as each event comes, is decided in `on_event`.
pub struct Cycle {
    config: Config,
    state: State,
    /// The position it wants, by instrument: the OMS sends the orders that get there.
    desired: HashMap<Instrument, Desired>,
}

impl Cycle {
    pub fn new(config: Config) -> Self {
        Self {
            config,
            state: State::default(),
            desired: HashMap::new(),
        }
    }
}

/// The timer that ends a phase.
const PHASE_OVER: u32 = 0;

impl<R> Traded<R> for Cycle {
    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers) {
        let begins = !self.state.started;
        if begins && !matches!(event.kind(), Kind::MarketData(_)) {
            return;
        }
        self.state.started = true;
        let over = matches!(event.kind(), Kind::Timer(Timer::Strategy(PHASE_OVER)));
        if over {
            self.state.phases += 1;
        }
        let all_over = self.state.phases >= 2 * self.config.cycles;
        if (begins || over) && !all_over {
            timers.start(PHASE_OVER, self.config.phase);
        }
        let want = Position::Flat;
        let want = if !all_over && self.state.phases.is_multiple_of(2) {
            Position::Long(self.config.quantity)
        } else {
            want
        };
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(self.config.instrument, desired);
        // ---------------------------------
        // New lines
        // ---------------------------------
        self.state.done = all_over && *pf.position(&self.config.instrument) == Position::Flat;
        // --------------------------------
        // END
        // --------------------------------
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
    // ---------------------------------
    // New lines
    // ---------------------------------

    fn done(&self) -> bool {
        self.state.done
    }
    // --------------------------------
    // END
    // --------------------------------
}
