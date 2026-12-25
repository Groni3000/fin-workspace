//! Step 6: on Binance: demo, testnet or live.
//!
//! `cargo run -p binance-example --bin cycle_step_6 -- backtest <recording> <quantity> [cycles]`
//! `cargo run -p binance-example --bin cycle_step_6 -- <demo|testnet|live> <symbol> <quantity> [cycles]`

mod config;
mod state;
mod strategy;

use std::process::ExitCode;
// ---------------------------------
// New lines
// ---------------------------------
use std::sync::OnceLock;
// --------------------------------
// END
// --------------------------------
use std::time::Duration;

// ---------------------------------
// New lines
// ---------------------------------
use binance_example::feed;
use binance_example::live::Market;
use binance_example::notify::{Flush, NOTIFY_TARGET};
// --------------------------------
// END
// --------------------------------
use binance_example::orders::BoxError;
// ---------------------------------
// New lines
// ---------------------------------
use binance_example::startup::{FLUSH_WAIT, Started};
// --------------------------------
// END
// --------------------------------
use binance_example::startup::{Printed, done};
use binance_example::{backtest, instruments, startup};
// ---------------------------------
// New lines
// ---------------------------------
use engine::event_loop::run;
// --------------------------------
// END
// --------------------------------
use engine::telemetry::SimClock;
use mdata::HasInstrument;
// ---------------------------------
// New lines
// ---------------------------------
use oms::manager::Oms;
// --------------------------------
// END
// --------------------------------

use config::Config;
use strategy::Cycle;

const USAGE: &str = concat!(
    "usage: ",
    env!("CARGO_BIN_NAME"),
    " backtest <recording> <quantity> [cycles]",
    // ---------------------------------
    // New lines
    // ---------------------------------
    "\n       ",
    env!("CARGO_BIN_NAME"),
    " demo|testnet|live <symbol> <quantity> [cycles]",
    // --------------------------------
    // END
    // --------------------------------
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
        // ---------------------------------
        // New lines
        // ---------------------------------
        Some(name @ ("demo" | "testnet" | "live")) => on_binance(name, args),
        // --------------------------------
        // END
        // --------------------------------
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

    let mut strategy = Printed {
        inner: Cycle::new(config),
        instrument: config.instrument,
    };
    let clock = SimClock::new();
    let (oms, pf) = backtest::run(candles, &mut strategy, &clock);
    println!("{}", done(&oms, &pf, config.instrument));
    println!(
        "{} fills, result before fees: {}",
        pf.fills().len(),
        backtest::result(&pf)
    );
    Ok(())
}

// ---------------------------------
// New lines
// ---------------------------------
/// Set once notifications are on.
static NOTIFIED: OnceLock<Flush> = OnceLock::new();

/// On Binance, with the keys of the profile `name`. The error that stops the run goes to the
/// notifications too, if they're on.
fn on_binance(name: &str, args: impl Iterator<Item = String>) -> Result<(), BoxError> {
    let result = trade(name, args);
    if let Err(e) = &result {
        tracing::error!("stopped: {e}");
    }
    if let Some(flush) = NOTIFIED.get()
        && !flush.wait(FLUSH_WAIT)
    {
        eprintln!("some error lines didn't reach Telegram in {FLUSH_WAIT:?}");
    }
    result
}

fn trade(name: &str, mut args: impl Iterator<Item = String>) -> Result<(), BoxError> {
    let symbol = args.next().ok_or(USAGE)?.to_uppercase();
    let Started {
        listed,
        rms,
        mut live,
        pf,
        clock,
    } = startup::startup(
        name,
        "cycle",
        &symbol,
        Market::Binance {
            symbol: symbol.clone(),
            watchdog: feed::Watchdog::default(),
        },
        &NOTIFIED,
    )?;
    let quantity = startup::quantity(&args.next().ok_or(USAGE)?, &listed)?;
    let cycles: u32 = args.next().map_or(Ok(3), |c| c.parse())?;

    let config = Config {
        instrument: listed.instrument,
        quantity,
        cycles,
        phase: PHASE,
    };
    let mut strategy = Printed {
        inner: Cycle::new(config),
        instrument: config.instrument,
    };
    let (oms, pf) = run(&mut live, &mut strategy, Oms::default(), pf, &rms, &clock);
    let done = done(&oms, &pf, config.instrument);
    if let Some(why) = live.stopped() {
        return Err(format!("{why}; {done}").into());
    }
    println!("{done}");
    tracing::info!(target: NOTIFY_TARGET, "{done}");
    Ok(())
}
// --------------------------------
// END
// --------------------------------
