use std::time::Duration;

use foldhash::HashMap;
use instrid::instruments::Instrument;
use jiff::Timestamp;
use oms::{desired::Desired, manager::Oms, portfolio::Portfolio, rms::NaiveRms};

use super::run;
use crate::{
    event::{Event, Kind},
    sim::{
        MarketExecutor, SimQueue,
        fixtures::{OHLC, Record, Stream, bar, spy},
    },
    strategy::{Timers, Traded},
    telemetry::SimClock,
};

/// Notes what each event is and the market data the clock says the strategy has; starts a 30 s
/// timer on the first candle.
struct Notes {
    clock: SimClock,
    seen: Vec<(&'static str, String)>,
    desired: HashMap<Instrument, Desired>,
}

impl Traded<Record> for Notes {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn on_event(&mut self, event: &Event<Record>, _pf: &Portfolio, timers: &mut Timers) {
        let what = match event.kind() {
            Kind::MarketData(_) => "candle",
            Kind::Timer(_) => "timer",
            other => panic!("unexpected {other:?}"),
        };
        if self.seen.is_empty() {
            timers.start(0, Duration::from_secs(30));
        }
        let md = self.clock.md().expect("a candle came first");
        self.seen.push((what, format!("{}/{}", md.start, md.end)));
    }
}

fn secs(time: &str) -> i64 {
    time.parse::<Timestamp>().expect("a valid time").as_second()
}

#[test]
fn the_clock_holds_the_last_candle_the_strategy_got() {
    let bars = vec![
        bar(spy(), secs("2026-12-09T19:03:00Z"), OHLC),
        bar(spy(), secs("2026-12-09T19:04:00Z"), OHLC),
    ];
    let mut queue = SimQueue::new(bars.into_iter() as Stream, MarketExecutor::new(0, 0, 0, 0));
    let clock = SimClock::new();
    let mut notes = Notes {
        clock: clock.clone(),
        seen: Vec::new(),
        desired: HashMap::default(),
    };

    run(
        &mut queue,
        &mut notes,
        Oms::default(),
        Portfolio::new(),
        &NaiveRms,
        &clock,
    );

    assert_eq!(
        notes.seen,
        [
            (
                "candle",
                "2026-12-09T19:03:00Z/2026-12-09T19:04:00Z".to_string()
            ),
            (
                "timer",
                "2026-12-09T19:03:00Z/2026-12-09T19:04:00Z".to_string()
            ),
            (
                "candle",
                "2026-12-09T19:04:00Z/2026-12-09T19:05:00Z".to_string()
            ),
        ]
    );
}
