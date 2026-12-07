//! Runs the [`cycle`](binance_example::strategies::cycle) strategy on live data: wants `quantity`
//! for 5 s, then nothing for 5 s, `cycles` times (default 3), and stops once flat after the
//! last: `cargo run -p binance-example --bin cycle -- <profile> <symbol> <quantity> [cycles]`.
//!
//! The first 5 s begin with the first candle with trades. Before it starts, it settles what the last run on this
//! profile left in its journal (`examples/binance/journal/<profile>-cycle.json`) and starts
//! holding what that says, takes the symbol's filters from Binance, and checks the fees: where
//! they're charged they must be paid in BNB, with at least [`rms::BNB_MIN`] free. Prints every
//! event; the order life cycle goes to the execution log in `examples/binance/logs/`. With a
//! `telegram` table in the profile, every error line also goes to that chat, and so does the
//! error or panic that stops it, or the end of a run that finishes. Ctrl-C stops it wherever it
//! is: what it holds then stays held, and the next start holds it too.

use std::cell::Cell;
use std::path::Path;
use std::process::ExitCode;
use std::rc::Rc;
use std::sync::OnceLock;
use std::time::Duration;

use binance_example::executor::RESOLVE_AT;
use binance_example::instruments::{self, Listed};
use binance_example::journal::{Journal, Settled};
use binance_example::live::{LiveQueue, Venue};
use binance_example::notify::{self, Flush, NOTIFY_TARGET, Telegram};
use binance_example::orders::{BoxError, trading_client};
use binance_example::profile::Profile;
use binance_example::rms::{self, BinanceRms, Observed};
use binance_example::strategies::cycle::{Config, Cycle};
use binance_example::{feed, user_feed};
use engine::event::{Event, EventSource, Kind};
use engine::event_loop::run;
use engine::strategy::{Timers, Traded};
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
const JOURNALS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/journal");

const PHASE: Duration = Duration::from_secs(5);
/// How long the end waits for error lines still on their way to Telegram.
const FLUSH_WAIT: Duration = Duration::from_secs(10);

/// Set once notifications are on.
static NOTIFIED: OnceLock<Flush> = OnceLock::new();

type Record = Tagged<Ohlcv>;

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
    let mut args = std::env::args().skip(1);
    let usage = "usage: cycle <profile> <symbol> <quantity> [cycles]";
    let name = args.next().ok_or(usage)?;
    let symbol = args.next().ok_or(usage)?.to_uppercase();
    let quantity: Quantity = args.next().ok_or(usage)?.parse()?;
    let cycles: u32 = args.next().map_or(Ok(3), |c| c.parse())?;

    let Started {
        listed,
        rms,
        live,
        pf,
        clock,
    } = startup(&name, &symbol)?;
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
        phase: PHASE,
    });
    let mut queue = Until {
        inner: live,
        done: cycle.done(),
    };
    let mut strategy = Printed {
        inner: cycle,
        instrument,
    };
    let (oms, pf) = run(&mut queue, &mut strategy, Oms::default(), pf, &rms, &clock);
    let done = format!(
        "done: held {}, {} orders unacked, {} working",
        pf.position(&instrument),
        oms.unacked().len(),
        oms.working().len()
    );
    println!("{done}");
    tracing::info!(target: NOTIFY_TARGET, "{done}");
    Ok(())
}

struct Started {
    listed: Listed,
    rms: BinanceRms<NaiveRms>,
    live: LiveQueue,
    /// What the journal says we hold.
    pf: Portfolio,
    clock: SimClock,
}

/// Loads the profile `name`, opens its journal, starts the logs (and the notifications, if the
/// profile has them: a first message checks the bot and the chat), settles what the last run left,
/// takes `symbol`'s filters from Binance, checks the fees, and starts the live queue. Prints what
/// it found.
fn startup(name: &str, symbol: &str) -> Result<Started, BoxError> {
    let ours = instruments::by_symbol(symbol).ok_or_else(|| {
        let listed: Vec<_> = instruments::all().iter().map(|l| l.symbol).collect();
        format!("{symbol} is not listed; listed: {}", listed.join(", "))
    })?;
    let profile = Profile::load(Path::new(PROFILES), name)?;
    let journal = Path::new(JOURNALS).join(format!("{name}-cycle.json"));
    let mut journal = Journal::open(&journal)?;

    let prefix = format!("cycle-{name}");
    let notifier = match &profile.telegram {
        None => {
            println!("notifications: off (no [{name}.telegram] in the profiles)");
            None
        }
        Some(bot) => {
            let telegram = Telegram::new(&bot.token, bot.chat_id)?;
            telegram
                .send(&format!("{prefix}: starting, errors come here"))
                .map_err(|e| format!("Telegram: {e}"))?;
            let (notifier, flush) = notify::start(prefix.clone(), telegram);
            flush.on_panic(FLUSH_WAIT);
            let _ = NOTIFIED.set(flush);
            println!("notifications: Telegram");
            Some(notifier)
        }
    };
    let clock = SimClock::new();
    telemetry::init_with(clock.clone(), LOGS, &prefix, notifier)?;
    println!("{symbol} on {name} ({:?}); logs in {LOGS}", profile.env);

    let observed = Observed::default();
    let (settled, listed, bnb_min) = tokio::runtime::Runtime::new()?.block_on(async {
        let client = trading_client(&profile)?;
        let wait_at_most = *RESOLVE_AT.last().expect("lookups");
        let settled = journal.restore(&client, wait_at_most).await?;
        let listed = instruments::refresh(&client, &[ours]).await?;
        let min = rms::BNB_MIN.parse()?;
        let bnb_min = rms::bnb_minimum(&client, &listed, min, &observed).await?;
        Ok::<_, BoxError>((settled, listed, bnb_min))
    })?;
    for (order, outcome) in settled {
        match outcome {
            Settled::Found(state, trades) => println!(
                "left by the last run: order {}, {} with {} trades",
                order.id,
                state.status,
                trades.len()
            ),
            Settled::NeverPlaced => {
                println!("left by the last run: order {}, never placed", order.id)
            }
        }
    }
    let mut pf = Portfolio::new();
    for fill in journal.held() {
        pf.push_fill(fill);
    }
    println!("held at the start: {}", pf.position(&ours.instrument));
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
        Some(journal),
    )?;
    Ok(Started {
        listed: ours,
        rms,
        live,
        pf,
        clock,
    })
}

/// Prints every event `inner` sees, with the position it wants after it.
struct Printed<S> {
    inner: S,
    instrument: Instrument,
}

impl<S: Traded<Record>> Traded<Record> for Printed<S> {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio, timers: &mut Timers) {
        self.inner.on_event(event, pf, timers);
        let held = pf.position(&self.instrument);
        let want = self
            .inner
            .desired()
            .get(&self.instrument)
            .map_or(Position::Flat, |d| *d.dp());
        let what = match event.kind() {
            Kind::MarketData(candle) => {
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
            Kind::Timer(timer) => format!("timer {timer:?}, held {held}, want {want}"),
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
