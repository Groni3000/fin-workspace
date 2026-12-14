//! `Kind::Held`: what the venue says we hold replaces what the portfolio holds, and the OMS
//! closes the gap from there. The fills so far stay.

use std::collections::VecDeque;

use engine::{
    event::{Event, EventSource, Kind},
    event_loop::run,
    strategy::{Timers, Traded},
    telemetry::SimClock,
};
use foldhash::HashMap;
use instrid::instruments::Instrument;
use jiff::Timestamp;
use oms::{
    desired::Desired,
    fill::Fill,
    holding::Holding,
    manager::Oms,
    portfolio::Portfolio,
    protocol::{Request, RequestSink, Timer},
    rms::NaiveRms,
};
use tradeprim::{Side, price::Price, quantity::Quantity};

use crate::common::{Record, position, spy};

/// Hands out `events`; keeps what is sent.
struct Scripted {
    events: VecDeque<Event<Record>>,
    sent: Vec<String>,
}

impl RequestSink for Scripted {
    fn submit(&mut self, request: Request) {
        if let Request::SendOrder(order) = request {
            let side = order.side();
            self.sent
                .push(format!("send {side:?} {}", order.quantity().qty()));
        }
    }
}

impl EventSource for Scripted {
    type Record = Record;

    fn next_event(&mut self) -> Option<Event<Record>> {
        self.events.pop_front()
    }
}

/// Wants 1 lot throughout; notes what it holds at each event.
struct WantsOne {
    desired: HashMap<Instrument, Desired>,
    seen: Vec<String>,
}

impl Traded<Record> for WantsOne {
    fn on_event(&mut self, event: &Event<Record>, pf: &Portfolio, _timers: &mut Timers) {
        let what = match event.kind() {
            Kind::Held(..) => "held",
            _ => "timer",
        };
        self.seen
            .push(format!("{what}: holds {}", pf.holding(&spy())));
    }

    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }
}

#[test]
fn what_the_venue_says_we_hold_replaces_what_the_simulator_filled() {
    let mut pf = Portfolio::new();
    pf.push_fill(Fill::new(
        "01a22ed1-d591-7147-86de-0d010f5e620e".parse().unwrap(),
        Timestamp::UNIX_EPOCH,
        spy(),
        Side::Buy,
        Quantity::from_str_unchecked("1").non_zero().unwrap(),
        Price::from_str_unchecked("100"),
    ));
    let mut want = Desired::new();
    want.set_desired_position(position(1));
    let mut strategy = WantsOne {
        desired: HashMap::from_iter([(spy(), want)]),
        seen: Vec::new(),
    };
    let mut queue = Scripted {
        events: VecDeque::from([
            Event::new(1, Kind::Timer(Timer::Strategy(0))),
            Event::new(
                2,
                Kind::Held(
                    spy(),
                    Holding::new(position(2), Price::from_str_unchecked("98.5")),
                ),
            ),
        ]),
        sent: Vec::new(),
    };

    let (_, pf) = run(
        &mut queue,
        &mut strategy,
        Oms::default(),
        pf,
        &NaiveRms,
        &SimClock::new(),
    );

    assert_eq!(
        strategy.seen,
        ["timer: holds 1 at 100", "held: holds 2 at 98.5"]
    );
    assert_eq!(queue.sent, ["send Sell 1"]);
    assert_eq!(pf.holding(&spy()).to_string(), "2 at 98.5");
    assert_eq!(pf.fills().len(), 1);
}
