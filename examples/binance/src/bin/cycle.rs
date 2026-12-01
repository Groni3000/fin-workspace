//! Runs the [`cycle`](binance_example::strategies::cycle) strategy on live data: wants `quantity`
//! for 5 candles, then nothing for 5, `cycles` times (default 3), and stops once flat after the
//! last: `cargo run -p binance-example --bin cycle -- <profile> <symbol> <quantity> [cycles]`.
//!
//! Candles without trades don't count. Before it starts, it takes the symbol's filters from
//! Binance and checks the fees: where they're charged they must be paid in BNB, with at least
//! [`rms::BNB_MIN`] free. Prints every event; the order life cycle goes to the execution log in
//! `examples/binance/logs/`. Ctrl-C stops it wherever it is: what it holds then stays held.

use std::cell::Cell;
use std::num::NonZeroU32;
use std::path::Path;
use std::process::ExitCode;
use std::rc::Rc;

use binance_example::instruments::{self, Listed};
use binance_example::live::{LiveQueue, Venue};
use binance_example::orders::{BoxError, trading_client};
use binance_example::profile::Profile;
use binance_example::rms::{self, BinanceRms, Observed};
use binance_example::strategies::cycle::{Config, Cycle};
use binance_example::{feed, user_feed};
use engine::event::{Event, EventSource, Kind};
use engine::event_loop::run;
use engine::strategy::Traded;
use engine::telemetry::{self, SimClock};
use foldhash::HashMap;
use instrid::instruments::Instrument;
use instrid::spec::Spec;
use jiff::Timestamp;
use mdata::ohlcv::Ohlcv;
use mdata::{Candle, Tagged};
use oms::desired::Desired;
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::protocol::{ExecEvent, RejectReason, Request, RequestSink};
use oms::rms::NaiveRms;
use tradeprim::position::Position;
use tradeprim::quantity::Quantity;

const PROFILES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/profiles.toml");
const LOGS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/logs");

const CANDLES: NonZeroU32 = NonZeroU32::new(5).unwrap();

type Record = Tagged<Ohlcv>;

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
    let usage = "usage: cycle <profile> <symbol> <quantity> [cycles]";
    let name = args.next().ok_or(usage)?;
    let symbol = args.next().ok_or(usage)?.to_uppercase();
    let quantity: Quantity = args.next().ok_or(usage)?.parse()?;
    let cycles: u32 = args.next().map_or(Ok(3), |c| c.parse())?;

    let (listed, rms, live, clock) = startup(&name, &symbol)?;
    let Listed {
        instrument, spec, ..
    } = listed;
    if !spec.is_qty_valid(quantity) {
        return Err(format!(
            "{quantity} {symbol}: not a whole number of steps of {} from {}",
            spec.step_qty().step(),
            spec.min_quantity()
        )
        .into());
    }
    let quantity = quantity.non_zero().ok_or(usage)?;

    let cycle = Cycle::new(Config {
        instrument,
        quantity,
        cycles,
        candles: CANDLES,
    });
    let mut queue = Until {
        inner: live,
        done: cycle.done(),
    };
    let mut strategy = Printed {
        inner: cycle,
        instrument,
    };
    let (oms, pf) = run(
        &mut queue,
        &mut strategy,
        Oms::default(),
        Portfolio::new(),
        &rms,
        &clock,
    );
    println!(
        "done: held {}, {} orders unacked, {} working",
        pf.position(&instrument),
        oms.unacked().len(),
        oms.working().len()
    );
    Ok(())
}

/// Loads the profile `name`, starts the logs, takes `symbol`'s filters from Binance, checks the
/// fees, and starts the live queue. Prints what it found.
fn startup(
    name: &str,
    symbol: &str,
) -> Result<(Listed, BinanceRms<NaiveRms>, LiveQueue, SimClock), BoxError> {
    let ours = instruments::by_symbol(symbol).ok_or_else(|| {
        let listed: Vec<_> = instruments::all().iter().map(|l| l.symbol).collect();
        format!("{symbol} is not listed; listed: {}", listed.join(", "))
    })?;
    let profile = Profile::load(Path::new(PROFILES), name)?;

    let clock = SimClock::new();
    telemetry::init(clock.clone(), LOGS, &format!("cycle-{name}"))?;
    println!("{symbol} on {name} ({:?}); logs in {LOGS}", profile.env);

    let observed = Observed::default();
    let (listed, bnb_min) = tokio::runtime::Runtime::new()?.block_on(async {
        let client = trading_client(&profile)?;
        let listed = instruments::refresh(&client, &[ours]).await?;
        let min = rms::BNB_MIN.parse()?;
        let bnb_min = rms::bnb_minimum(&client, &listed, min, &observed).await?;
        Ok::<_, BoxError>((listed, bnb_min))
    })?;
    match bnb_min {
        Some(min) => println!(
            "fees paid in BNB: {} free, buys stop below {min}",
            observed.bnb().map_or("?".to_string(), |b| b.to_string())
        ),
        None => println!("no fees charged"),
    }
    let ours = listed[0];
    let rms = BinanceRms::new(NaiveRms, listed, observed.clone(), bnb_min);
    let live = LiveQueue::start(
        Venue::new(&profile)?,
        symbol.to_string(),
        feed::Watchdog::default(),
        user_feed::Watchdog::default(),
        observed,
    )?;
    Ok((ours, rms, live, clock))
}

/// Prints every event `inner` sees, with the position it wants after it.
struct Printed<S> {
    inner: S,
    instrument: Instrument,
}

impl<S: Traded<Record>> Traded<Record> for Printed<S> {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio) {
        self.inner.on_event(event, pf);
        let held = pf.position(&self.instrument);
        let what = match event.kind() {
            Kind::MarketData(candle) => {
                let want = self
                    .inner
                    .desired()
                    .get(&self.instrument)
                    .map_or(Position::Flat, |d| *d.dp());
                format!("candle {}, held {held}, want {want}", candle.close())
            }
            Kind::Exec(ExecEvent::Ack(_)) => "ack".to_string(),
            Kind::Exec(ExecEvent::Fill(fill)) => format!(
                "fill {:?} {} @ {}, held {held}",
                fill.side(),
                fill.quantity().qty(),
                fill.price()
            ),
            Kind::Exec(ExecEvent::Reject(_, RejectReason::Venue(why))) => format!("reject: {why}"),
            Kind::Exec(other) => format!("{other:?}"),
            Kind::FeedError(error) => format!("feed error: {error}"),
        };
        let at = Timestamp::from_nanosecond(event.ts().into())
            .expect("i64 nanoseconds are in range")
            .strftime("%H:%M:%S%.3f");
        println!("{at}  {what}");
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        self.inner.desired()
    }
}

/// The live queue, until the strategy is done.
struct Until {
    inner: LiveQueue,
    done: Rc<Cell<bool>>,
}

impl RequestSink for Until {
    fn submit(&mut self, request: Request) {
        self.inner.submit(request);
    }
}

impl EventSource for Until {
    type Record = Record;

    fn next_event(&mut self) -> Option<Event<Record>> {
        if self.done.get() {
            return None;
        }
        self.inner.next_event()
    }
}
