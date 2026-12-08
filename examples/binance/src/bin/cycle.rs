//! Runs the [`cycle`](binance_example::strategies::cycle) strategy: wants `quantity` for 5 s,
//! then nothing for 5 s, `cycles` times (default 3), and stops once flat after the last. The
//! first 5 s begin with the first candle with trades.
//!
//! `cargo run -p binance-example --bin cycle -- backtest <recording> <quantity> [cycles]` runs it
//! over a recording of the market data stream (the `record` bin writes them), in the simulator:
//! orders fill at the next candle's open. Prints every event, then the result before fees.
//!
//! `cargo run -p binance-example --bin cycle -- live <profile> <symbol> <quantity> [cycles]` runs
//! it on Binance. Before it starts, it settles what the last run on this profile left in its journal (`examples/binance/journal/<profile>-cycle.json`) and starts
//! holding what that says, takes the symbol's filters from Binance, and checks the fees: where
//! they're charged they must be paid in BNB, with at least [`rms::BNB_MIN`](binance_example::rms::BNB_MIN) free. Prints every
//! event; the order life cycle goes to the execution log in `examples/binance/logs/`. With a
//! `telegram` table in the profile, every error line also goes to that chat, and so does the
//! error or panic that stops it, or the end of a run that finishes. Ctrl-C stops it wherever it
//! is: what it holds then stays held, and the next start holds it too.

use std::process::ExitCode;
use std::sync::OnceLock;
use std::time::Duration;

use binance_example::backtest;
use binance_example::feed;
use binance_example::instruments::{self, Listed};
use binance_example::live::Market;
use binance_example::notify::{Flush, NOTIFY_TARGET};
use binance_example::orders::BoxError;
use binance_example::startup::{self, FLUSH_WAIT, LOGS, Printed, Started, done};
use binance_example::strategies::cycle::{Config, Cycle};
use engine::event_loop::run;
use engine::telemetry::{self, SimClock};
use mdata::HasInstrument;
use oms::manager::Oms;
use tradeprim::position::NonZeroQuantity;

const PHASE: Duration = Duration::from_secs(5);

/// Set once notifications are on.
static NOTIFIED: OnceLock<Flush> = OnceLock::new();

fn main() -> ExitCode {
    let result = start();
    if let Err(e) = &result {
        eprintln!("error: {e}");
        tracing::error!("stopped: {e}");
    }
    if let Some(flush) = NOTIFIED.get()
        && !flush.wait(FLUSH_WAIT)
    {
        eprintln!("some error lines didn't reach Telegram in {FLUSH_WAIT:?}");
    }
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(_) => ExitCode::FAILURE,
    }
}

fn start() -> Result<(), BoxError> {
    let usage = "usage: cycle backtest <recording> <quantity> [cycles]\n       cycle live <profile> <symbol> <quantity> [cycles]";
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("backtest") => backtest(args).map_err(|e| usage_on_missing(e, usage)),
        Some("live") => live(args).map_err(|e| usage_on_missing(e, usage)),
        _ => Err(usage.into()),
    }
}

/// A missing argument says how to call the bin.
fn usage_on_missing(e: BoxError, usage: &str) -> BoxError {
    if e.to_string() == MISSING {
        usage.into()
    } else {
        e
    }
}

const MISSING: &str = "missing argument";

/// The quantity and the cycles, the last two arguments of either mode.
fn quantity_and_cycles(
    mut args: impl Iterator<Item = String>,
    listed: &Listed,
) -> Result<(NonZeroQuantity, u32), BoxError> {
    let quantity = startup::quantity(&args.next().ok_or(MISSING)?, listed)?;
    let cycles: u32 = args.next().map_or(Ok(3), |c| c.parse())?;
    Ok((quantity, cycles))
}

/// Over a recording, in the simulator.
fn backtest(mut args: impl Iterator<Item = String>) -> Result<(), BoxError> {
    let path = args.next().ok_or(MISSING)?;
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
    let (quantity, cycles) = quantity_and_cycles(args, &listed)?;

    let clock = SimClock::new();
    telemetry::init(clock.clone(), LOGS, "cycle-backtest")?;
    println!(
        "{} from {path}: {} candles with trades; logs in {LOGS}",
        listed.symbol,
        candles.len()
    );
    let instrument = listed.instrument;
    let cycle = Cycle::new(Config {
        instrument,
        quantity,
        cycles,
        phase: PHASE,
    });
    let mut strategy = Printed {
        inner: cycle,
        instrument,
    };
    let (oms, pf) = backtest::run(candles, &mut strategy, &clock);
    println!("{}", done(&oms, &pf, instrument));
    println!(
        "{} fills, result before fees: {}",
        pf.fills().len(),
        backtest::result(&pf)
    );
    Ok(())
}

/// On Binance, with the profile's keys.
fn live(mut args: impl Iterator<Item = String>) -> Result<(), BoxError> {
    let name = args.next().ok_or(MISSING)?;
    let symbol = args.next().ok_or(MISSING)?.to_uppercase();

    let Started {
        listed,
        rms,
        mut live,
        pf,
        clock,
    } = startup::startup(
        &name,
        "cycle",
        &symbol,
        Market::Binance {
            symbol: symbol.clone(),
            watchdog: feed::Watchdog::default(),
        },
        &NOTIFIED,
    )?;
    let (quantity, cycles) = quantity_and_cycles(args, &listed)?;

    let instrument = listed.instrument;
    let cycle = Cycle::new(Config {
        instrument,
        quantity,
        cycles,
        phase: PHASE,
    });
    let mut strategy = Printed {
        inner: cycle,
        instrument,
    };
    let (oms, pf) = run(&mut live, &mut strategy, Oms::default(), pf, &rms, &clock);
    let done = done(&oms, &pf, instrument);
    if let Some(why) = live.stopped() {
        return Err(format!("{why}; {done}").into());
    }
    println!("{done}");
    tracing::info!(target: NOTIFY_TARGET, "{done}");
    Ok(())
}
