//! How many candles a second a backtest gets through: one-minute candles through `SimQueue`
//! and `MarketExecutor`, with nothing on top. No tracing subscriber is set, so the log lines
//! along the way cost next to nothing; a real run's logging is not measured here.

use std::convert::Infallible;
use std::hint::black_box;

use criterion::{Criterion, Throughput, criterion_group, criterion_main};
use engine::event::EventSource;
use engine::event_loop::run;
use engine::sim::{MarketExecutor, SimQueue};
use engine::strategy::{Timers, Traded};
use engine::telemetry::SimClock;
use foldhash::{HashMap, HashMapExt};
use instrid::asset::{Asset, AssetClass};
use instrid::instruments::{Instrument, Stock};
use instrid::mic::Mic;
use jiff::{SignedDuration, Timestamp};
use mdata::{Ohlcv, Tagged};
use oms::desired::Desired;
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::rms::NaiveRms;
use tradeprim::currency::Currency;
use tradeprim::position::Position;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;
use tradeprim::volume::Volume;

type Record = Tagged<Ohlcv>;
type Candles<'a> = std::iter::Copied<std::slice::Iter<'a, Result<Record, Infallible>>>;
type Queue<'a> = SimQueue<Candles<'a>, MarketExecutor>;

/// About 70 days of a futures contract's one-minute candles.
const CANDLES: usize = 100_000;
/// 200 ms for every answer of the simulated venue.
const LATENCY: u64 = 200_000_000;

fn spy() -> Instrument {
    Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).expect("valid asset"),
        Asset::new("USD", AssetClass::Currency).expect("valid asset"),
        Mic::arcx(),
        Currency::usd().into(),
    ))
}

/// One a minute, prices wandering in quarter points around 6850.
fn candles() -> Vec<Result<Record, Infallible>> {
    let quarter = Price::SCALE / 4;
    (0..CANDLES as i64)
        .map(|i| {
            let ts = Timestamp::from_second(1_700_000_000 + i * 60).expect("valid timestamp");
            let open = 6850 * Price::SCALE + (i % 40 - 20) * quarter;
            let px = |raw| Price::new(raw).expect("in range");
            Ok(Tagged::new(
                spy(),
                Ohlcv::new(
                    ts..ts + SignedDuration::from_mins(1),
                    px(open),
                    px(open + 2 * quarter),
                    px(open - 2 * quarter),
                    px(open + quarter),
                    Volume::from_units(1000),
                ),
            ))
        })
        .collect()
}

fn queue(candles: &[Result<Record, Infallible>]) -> Queue<'_> {
    SimQueue::new(
        candles.iter().copied(),
        MarketExecutor::new(LATENCY, LATENCY, LATENCY, LATENCY),
    )
}

/// Wants one lot for `every` candles, then nothing for `every`: an order each `every`
/// candles. `None` wants nothing ever.
struct Trader {
    every: Option<usize>,
    seen: usize,
    desired: HashMap<Instrument, Desired>,
}

impl Trader {
    fn new(every: Option<usize>) -> Self {
        Self {
            every,
            seen: 0,
            desired: HashMap::new(),
        }
    }
}

impl Traded<Record> for Trader {
    fn on_market_data(&mut self, _md: &Record, _pf: &Portfolio, _timers: &mut Timers) {
        self.seen += 1;
        let Some(every) = self.every else {
            return;
        };
        let lot = Quantity::from_str_unchecked("1").non_zero().expect("one");
        let want = if (self.seen / every).is_multiple_of(2) {
            Position::Flat
        } else {
            Position::Long(lot)
        };
        let mut desired = Desired::new();
        desired.set_desired_position(want);
        self.desired.insert(spy(), desired);
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}

fn backtest(queue: &mut Queue<'_>, every: Option<usize>) -> (Trader, Portfolio) {
    let mut trader = Trader::new(every);
    let (_, pf) = run(
        queue,
        &mut trader,
        Oms::default(),
        Portfolio::new(),
        &NaiveRms,
        &SimClock::new(),
    );
    (trader, pf)
}

fn throughput(c: &mut Criterion) {
    let candles = candles();
    // What each case does: every candle seen, and the fills it should get. The wanted position
    // changes on candle `every`, `2 * every`, ...; the change on the last candle has no next
    // candle to fill at.
    for (every, fills) in [(None, 0), (Some(10), 9_999), (Some(2), 49_999)] {
        let (trader, pf) = backtest(&mut queue(&candles), every);
        assert_eq!(
            (trader.seen, pf.fills().len()),
            (CANDLES, fills),
            "{every:?}"
        );
    }

    let mut group = c.benchmark_group("candles");
    group.throughput(Throughput::Elements(CANDLES as u64));
    group.sample_size(20);
    group.bench_function("queue only", |b| {
        b.iter(|| {
            let mut queue = queue(&candles);
            while let Some(event) = queue.next_event() {
                black_box(event);
            }
        })
    });
    for (name, every) in [
        ("no orders", None),
        ("an order every 10 candles", Some(10)),
        ("an order every 2 candles", Some(2)),
    ] {
        group.bench_function(name, |b| b.iter(|| backtest(&mut queue(&candles), every)));
    }
    group.finish();
}

criterion_group!(benches, throughput);
criterion_main!(benches);
