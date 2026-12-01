//! Holds a quantity for some candles, then nothing for as many, a few times over: a strategy
//! that only trades, to see the whole order life cycle on a venue.

mod config;
mod state;
mod strategy;

pub use config::Config;
pub use strategy::Cycle;
