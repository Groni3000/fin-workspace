use engine::event::Event;
// ---------------------------------
// New lines
// ---------------------------------
use engine::event::Kind;
// --------------------------------
// END
// --------------------------------
use engine::strategy::{Timers, Traded};
use foldhash::{HashMap, HashMapExt};
use instrid::instruments::Instrument;
use oms::desired::Desired;
use oms::portfolio::Portfolio;
// ---------------------------------
// New lines
// ---------------------------------
use oms::protocol::Timer;
// --------------------------------
// END
// --------------------------------
use tradeprim::position::Position;

use super::config::Config;
// ---------------------------------
// New lines
// ---------------------------------
use super::state::State;
// --------------------------------
// END
// --------------------------------

/// The strategy: what it wants, as each event comes, is decided in `on_event`.
pub struct Cycle {
    config: Config,
    // ---------------------------------
    // New lines
    // ---------------------------------
    state: State,
    // --------------------------------
    // END
    // --------------------------------
    /// The position it wants, by instrument: the OMS sends the orders that get there.
    desired: HashMap<Instrument, Desired>,
}

impl Cycle {
    pub fn new(config: Config) -> Self {
        Self {
            config,
            // ---------------------------------
            // New lines
            // ---------------------------------
            state: State::default(),
            // --------------------------------
            // END
            // --------------------------------
            desired: HashMap::new(),
        }
    }
}

// ---------------------------------
// New lines
// ---------------------------------
/// The timer that ends a phase.
const PHASE_OVER: u32 = 0;
// --------------------------------
// END
// --------------------------------

impl<R> Traded<R> for Cycle {
    fn on_event(&mut self, event: &Event<R>, _: &Portfolio, timers: &mut Timers) {
        // ---------------------------------
        // New lines
        // ---------------------------------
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
        // --------------------------------
        // END
        // --------------------------------
        let want = Position::Flat;
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(self.config.instrument, desired);
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}
