use std::num::NonZeroU32;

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
    /// Candles per phase: this many holding, then as many flat.
    pub candles: NonZeroU32,
}
