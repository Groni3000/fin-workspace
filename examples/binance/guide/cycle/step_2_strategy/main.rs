//! Step 2: a strategy that only watches, run over a recording.
//!
//! `cargo run -p binance-example --bin cycle_step_2 -- backtest <recording> <quantity> [cycles]`

mod config;
// ---------------------------------
// New lines
// ---------------------------------
mod strategy;
// --------------------------------
// END
// --------------------------------

use std::process::ExitCode;
use std::time::Duration;

use binance_example::orders::BoxError;
// ---------------------------------
// New lines
// ---------------------------------
use binance_example::startup::{Printed, done};
// --------------------------------
// END
// --------------------------------
use binance_example::{backtest, instruments, startup};
// ---------------------------------
// New lines
// ---------------------------------
use engine::telemetry::SimClock;
// --------------------------------
// END
// --------------------------------
use mdata::HasInstrument;

use config::Config;
// ---------------------------------
// New lines
// ---------------------------------
use strategy::Cycle;
// --------------------------------
// END
// --------------------------------

const USAGE: &str = concat!(
    "usage: ",
    env!("CARGO_BIN_NAME"),
    " backtest <recording> <quantity> [cycles]"
);

const PHASE: Duration = Duration::from_secs(5);

fn main() -> ExitCode {
    match start() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn start() -> Result<(), BoxError> {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("backtest") => backtest(args),
        _ => Err(USAGE.into()),
    }
}

/// Over a recording, in the simulator.
fn backtest(mut args: impl Iterator<Item = String>) -> Result<(), BoxError> {
    let path = args.next().ok_or(USAGE)?;
    let recording =
        std::fs::read_to_string(&path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let candles = backtest::candles(&recording)?;
    let first = candles
        .first()
        .ok_or("no candle with trades in the recording")?;
    let listed = *instruments::all()
        .iter()
        .find(|listed| listed.instrument == first.instrument())
        .ok_or("the recording's symbol is not listed")?;
    let quantity = startup::quantity(&args.next().ok_or(USAGE)?, &listed)?;
    let cycles: u32 = args.next().map_or(Ok(3), |c| c.parse())?;

    let config = Config {
        instrument: listed.instrument,
        quantity,
        cycles,
        phase: PHASE,
    };
    println!(
        "{} from {path}: {} candles with trades",
        listed.symbol,
        candles.len()
    );
    println!("config:");
    println!("  instrument  {}", config.instrument);
    println!("  quantity    {}", config.quantity.qty());
    println!("  cycles      {}", config.cycles);
    println!("  phase       {:?}", config.phase);
    // ---------------------------------
    // New lines
    // ---------------------------------

    let mut strategy = Printed {
        inner: Cycle::new(config),
        instrument: config.instrument,
    };
    let clock = SimClock::new();
    let (oms, pf) = backtest::run(candles, &mut strategy, &clock);
    println!("{}", done(&oms, &pf, config.instrument));
    // --------------------------------
    // END
    // --------------------------------
    Ok(())
}
