//! What a bin that trades on Binance does before its strategy starts, and how it shows the run.

use std::path::Path;
use std::sync::OnceLock;
use std::time::Duration;

use engine::event::{Event, Kind};
use engine::liveness::{Defaults, Liveness};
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
use oms::protocol::{ExecEvent, RejectReason};
use oms::rms::NaiveRms;
use tradeprim::position::{NonZeroQuantity, Position};
use tradeprim::quantity::Quantity;

use crate::executor::RESOLVE_AT;
use crate::instruments::{self, Listed};
use crate::journal::{Journal, Settled};
use crate::live::{LiveQueue, Market, Venue};
use crate::notify::{self, Flush, Telegram};
use crate::orders::{BoxError, trading_client};
use crate::profile::Profile;
use crate::rms::{self, BinanceRms, Observed};
use crate::user_feed;

pub const PROFILES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/profiles.toml");
pub const LOGS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/logs");
const JOURNALS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/journal");

/// How long the end waits for error lines still on their way to Telegram.
pub const FLUSH_WAIT: Duration = Duration::from_secs(10);

type Record = Tagged<Ohlcv>;

pub struct Started {
    pub listed: Listed,
    pub rms: BinanceRms<NaiveRms>,
    pub live: LiveQueue,
    /// What the journal says we hold.
    pub pf: Portfolio,
    pub clock: SimClock,
}

/// Loads the profile `name`, opens the journal of `bin` on it
/// (`examples/binance/journal/<name>-<bin>.json`), starts the logs (`<bin>-<name>`, and the
/// notifications, if the profile has them: a first message checks the bot and the chat; their
/// [`Flush`] goes to `notified`), settles what the last run left, takes `symbol`'s filters from
/// Binance, checks the fees, and starts the live queue on the candles of `market`. Prints what
/// it found.
pub fn startup(
    name: &str,
    bin: &str,
    symbol: &str,
    market: Market,
    notified: &OnceLock<Flush>,
) -> Result<Started, BoxError> {
    let ours = instruments::by_symbol(symbol).ok_or_else(|| {
        let listed: Vec<_> = instruments::all().iter().map(|l| l.symbol).collect();
        format!("{symbol} is not listed; listed: {}", listed.join(", "))
    })?;
    let profile = Profile::load(Path::new(PROFILES), name)?;
    let journal = Path::new(JOURNALS).join(format!("{name}-{bin}.json"));
    let mut journal = Journal::open(&journal)?;

    let prefix = format!("{bin}-{name}");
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
            let _ = notified.set(flush);
            println!("notifications: Telegram");
            Some(notifier)
        }
    };
    let clock = SimClock::wall();
    telemetry::init_with(clock.clone(), LOGS, &prefix, notifier)?;
    crate::log_panics();
    if let Some(flush) = notified.get() {
        flush.on_panic(FLUSH_WAIT);
    }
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
        market,
        user_feed::Watchdog::default(),
        observed,
        Some(journal),
        Liveness::new(Defaults, profile.liveness, Timestamp::now()),
    )?;
    Ok(Started {
        listed: ours,
        rms,
        live,
        pf,
        clock,
    })
}

/// `quantity` of `listed`, if Binance takes it.
pub fn quantity(quantity: &str, listed: &Listed) -> Result<NonZeroQuantity, BoxError> {
    let quantity: Quantity = quantity.parse()?;
    let spec = &listed.spec;
    if !spec.is_qty_valid(quantity) {
        return Err(format!(
            "{quantity} {}: not a whole number of steps of {} from {}",
            listed.symbol,
            spec.step_qty().step(),
            spec.min_quantity()
        )
        .into());
    }
    Ok(quantity.non_zero().ok_or("a quantity of 0")?)
}

/// How a run ended.
pub fn done(oms: &Oms, pf: &Portfolio, instrument: Instrument) -> String {
    format!(
        "done: held {}, {} orders unacked, {} working",
        pf.holding(&instrument),
        oms.unacked().len(),
        oms.working().len()
    )
}

/// Prints every event `inner` sees, with the position it wants after it.
pub struct Printed<S> {
    pub inner: S,
    pub instrument: Instrument,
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
            Kind::Held(..) => format!("Binance says held {held}, want {want}"),
            Kind::MarketClosed(_) => format!("market closed, held {held}, want {want}"),
            Kind::MarketOpen(_) => format!("market open, held {held}, want {want}"),
        };
        let at = Timestamp::from_nanosecond(event.ts().into())
            .expect("i64 nanoseconds are in range")
            .strftime("%H:%M:%S%.3f");
        println!("{at}  {what}");
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        self.inner.desired()
    }

    fn done(&self) -> bool {
        self.inner.done()
    }
}

#[cfg(test)]
mod tests {
    use oms::holding::Holding;
    use tradeprim::{position::Position, price::Price, quantity::Quantity};

    use super::*;
    use crate::instruments;

    #[test]
    fn the_end_line_says_what_is_held_and_at_what_price() {
        let instrument = instruments::btc_usdt().instrument;
        let mut pf = Portfolio::new();
        assert_eq!(
            done(&Oms::default(), &pf, instrument),
            "done: held 0, 0 orders unacked, 0 working"
        );
        let qty = Quantity::from_str_unchecked("0.0002").non_zero().unwrap();
        let entry = Price::from_str_unchecked("97250.5");
        pf.set_holding(instrument, Holding::new(Position::Long(qty), entry));
        assert_eq!(
            done(&Oms::default(), &pf, instrument),
            "done: held 0.0002 at 97250.5, 0 orders unacked, 0 working"
        );
    }
}
