//! The [`cycle`](binance_example::strategies::cycle) strategy on a recording the `record` bin is
//! still writing: in the simulator over what's in it, on Binance once its candles are current.
//! See `README.md` next to this file.
//!
//! `cargo run -p binance-example --bin kafka_like -- <recording> <quantity> <cycles>`

use std::path::Path;
use std::process::ExitCode;
use std::sync::OnceLock;
use std::time::Duration;

use binance_example::live::Market;
use binance_example::notify::{Flush, NOTIFY_TARGET};
use binance_example::orders::BoxError;
use binance_example::startup::{self, FLUSH_WAIT, Printed, Started, done};
use binance_example::strategies::cycle::{Config, Cycle};
use engine::event_loop::run;
use oms::manager::Oms;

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
    let usage = "usage: kafka_like <recording> <quantity> <cycles>";
    let mut args = std::env::args().skip(1);
    let (Some(path), Some(quantity), Some(cycles)) = (args.next(), args.next(), args.next()) else {
        return Err(usage.into());
    };
    let cycles: u32 = cycles.parse()?;
    let (name, symbol) = profile_and_symbol(Path::new(&path))?;
    println!("candles from {path}");

    let Started {
        listed,
        rms,
        mut live,
        pf,
        clock,
    } = startup::startup(
        &name,
        "kafka_like",
        &symbol,
        Market::Recording(path.into()),
        &NOTIFIED,
    )?;
    let quantity = startup::quantity(&quantity, &listed)?;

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

/// The profile and the symbol a recording was made on, from its name:
/// `<profile>-<symbol>-kline_1s-<start>.tsv`, as `record` names it.
fn profile_and_symbol(recording: &Path) -> Result<(String, String), BoxError> {
    let named = || {
        let stem = recording.file_stem()?.to_str()?;
        let (made_on, _start) = stem.split_once("-kline_1s-")?;
        let (profile, symbol) = made_on.rsplit_once('-')?;
        Some((profile.to_string(), symbol.to_string()))
    };
    named().ok_or_else(|| {
        format!(
            "{}: not named `<profile>-<symbol>-kline_1s-<start>.tsv`, as `record` names it",
            recording.display()
        )
        .into()
    })
}
