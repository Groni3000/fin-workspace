use std::time::Duration;

use instrid::instruments::Instrument;
use tradeprim::position::NonZeroQuantity;

/// What a run is set up with, fixed for the whole run.
#[derive(Debug, Clone, Copy)]
pub struct Config {
    pub instrument: Instrument,
    /// The position wanted while holding.
    pub quantity: NonZeroQuantity,
    /// How many times it holds and lets go. Done after the last.
    pub cycles: u32,
    /// How long it holds, then how long it's flat.
    pub phase: Duration,
}
