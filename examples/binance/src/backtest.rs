//! A backtest over a recording of the market data stream (the `record` bin writes them): the
//! same strategy as a live run, over the simulator instead of Binance.

use engine::event_loop::run as run_loop;
use engine::sim::{MarketExecutor, SimQueue};
use engine::strategy::Traded;
use engine::telemetry::SimClock;
use jiff::SignedDuration;
use mdata::ohlcv::Ohlcv;
use mdata::{HasTimestamp, HasVolume, Tagged};
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::rms::NaiveRms;
use tradeprim::Side;
use tradeprim::quote_notional::QuoteNotional;
use tradeprim::volume::Volume;

use crate::gap::{GapTracker, Seen};
use crate::kline::{self, Message};
use crate::orders::BoxError;

pub type Record = Tagged<Ohlcv>;

/// From sending an order to Binance's answer, about what demo takes (100–200 ms).
pub const LATENCY_NS: u64 = 150_000_000;

/// The candles of a recording as the live queue hands them out: those without trades skipped,
/// repeats dropped. Lines other than candles (the connection opening, pings, replies) are
/// skipped too.
pub fn candles(recording: &str) -> Result<Vec<Record>, BoxError> {
    let mut tracker = GapTracker::new(SignedDuration::from_secs(1));
    let mut candles = Vec::new();
    for (n, line) in recording.lines().enumerate() {
        let mut fields = line.splitn(3, '\t');
        let (Some(_received), Some(kind), Some(payload)) =
            (fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("line {}: not `time<TAB>kind<TAB>payload`", n + 1).into());
        };
        if kind != "message" {
            continue;
        }
        let Message::Kline(k) = kline::parse(payload, crate::instruments::symbols())
            .map_err(|e| format!("line {}: {e}", n + 1))?
        else {
            continue;
        };
        if matches!(tracker.see(k.candle.timestamp()), Seen::Repeat)
            || k.candle.volume() == Volume::ZERO
        {
            continue;
        }
        candles.push(k.candle);
    }
    Ok(candles)
}

/// Runs `strategy` over `candles` until they end or it is done, starting flat. A market order
/// fills at the next candle's open, its time and price; every answer, the fill too, reaches the
/// strategy [`LATENCY_NS`] after. The RMS checks nothing
/// Binance-specific: a quantity Binance would refuse fills here.
pub fn run<S: Traded<Record>>(
    candles: Vec<Record>,
    strategy: &mut S,
    clock: &SimClock,
) -> (Oms, Portfolio) {
    let md = candles.into_iter().map(Ok::<_, std::convert::Infallible>);
    let executor = MarketExecutor::new(LATENCY_NS, LATENCY_NS, LATENCY_NS, LATENCY_NS);
    let mut queue = SimQueue::new(md, executor);
    run_loop(
        &mut queue,
        strategy,
        Oms::default(),
        Portfolio::new(),
        &NaiveRms,
        clock,
    )
}

/// What the sells brought in, less what the buys cost, in the quote asset.
pub fn result(pf: &Portfolio) -> QuoteNotional {
    let raw: i128 = pf
        .fills()
        .iter()
        .map(|fill| {
            let value = (fill.quantity().qty() * fill.price()).value();
            match fill.side() {
                Side::Buy => -value,
                Side::Sell => value,
            }
        })
        .sum();
    QuoteNotional::new(raw).expect("in range")
}
