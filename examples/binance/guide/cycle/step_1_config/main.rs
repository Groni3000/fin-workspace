//! Step 1: the config. Reads the arguments, makes the config of a run from them, and prints it.
//!
//! `cargo run -p binance-example --bin cycle_step_1 -- backtest <recording> <quantity> [cycles]`

mod config;

use std::process::ExitCode;
use std::time::Duration;

use binance_example::orders::BoxError;
use binance_example::{backtest, instruments, startup};
use mdata::HasInstrument;

use config::Config;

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
    Ok(())
}
