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
/// times. The first phase begins with the first candle. Done once flat after the last.
pub struct Cycle {
    config: Config,
    state: State,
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
        let Config {
            instrument,
            quantity,
            cycles,
            phase,
        } = self.config;
        let begins = !self.state.started;
        if begins && !matches!(event.kind(), Kind::MarketData(_)) {
            return;
        }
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
        self.state.done = all_over && *pf.position(&instrument) == Position::Flat;
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn done(&self) -> bool {
        self.state.done
    }
}
