//! A strategy that buys on the first candle and exits 90 s after its fill, on a timer: the exit
//! goes out between two candles, at the timer's time.

use std::time::Duration;

use engine::{
    event::{Event, Kind},
    strategy::{Timers, Traded},
};
use foldhash::HashMap;
use instrid::instruments::Instrument;
use mdata::Candle;
use oms::{
    desired::Desired,
    portfolio::Portfolio,
    protocol::{ExecEvent, Timer},
    rms::NaiveRms,
};
use tradeprim::Side;

use super::queue;
use crate::common::{Record, event_line, position, run_traced, spy};

const EXIT: u32 = 1;

struct ExitAfter {
    hold: Duration,
    desired: HashMap<Instrument, Desired>,
}

impl ExitAfter {
    fn want(&mut self, lots: i64) {
        let mut want = Desired::new();
        want.set_desired_position(position(lots));
        self.desired.insert(spy(), want);
    }
}

impl Traded<Record> for ExitAfter {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio, timers: &mut Timers) {
        let what = match event.kind() {
            Kind::MarketData(candle) if self.desired.is_empty() => {
                self.want(1);
                format!("candle {}, want 1", candle.open())
            }
            Kind::MarketData(candle) => format!("candle {}", candle.open()),
            Kind::Exec(ExecEvent::Fill(fill)) if fill.side() == Side::Buy => {
                timers.start(EXIT, self.hold);
                event_line(event, pf)
            }
            Kind::Timer(Timer::Strategy(EXIT)) => {
                self.want(0);
                "exit timer, want 0".to_string()
            }
            _ => event_line(event, pf),
        };
        tracing::info!(target: "trace", "{what}");
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}

#[test]
fn the_exit_goes_out_on_the_timer_between_two_candles() {
    let mut strategy = ExitAfter {
        hold: Duration::from_secs(90),
        desired: HashMap::default(),
    };
    let (trace, _, pf) = run_traced(
        queue(&["100", "101", "102", "103"]),
        &mut strategy,
        &NaiveRms,
    );

    assert_eq!(
        trace,
        [
            "01:00.000  candle 100, want 1",
            "01:00.000  send Market Buy 1",
            "01:00.200  ack",
            "02:00.000  candle 101",
            "02:00.200  fill Buy 1 @ 101, held 1",
            "02:00.200  StartTimer(Strategy(1), 90s)",
            "03:00.000  candle 102",
            "03:30.200  exit timer, want 0",
            "03:30.200  send Market Sell 1",
            "03:30.400  ack",
            "04:00.000  candle 103",
            "04:00.200  fill Sell 1 @ 103, held 0",
        ]
    );
    assert_eq!(pf.position(&spy()), &position(0));
}
