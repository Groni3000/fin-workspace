//! The whole pipeline over quotes: a record with a bid, an ask and a time, which is no candle
//! and has no last price, and an executor that fills on it.

use engine::{
    event::{Event, Kind, Scheduler},
    event_loop::run,
    executor::Executor,
    sim::SimQueue,
    strategy::{Timers, Traded},
    telemetry::SimClock,
};
use foldhash::{HashMap, HashMapExt};
use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use jiff::Timestamp;
use mdata::{HasEnd, HasTimestamp};
use oms::{
    desired::Desired,
    fill::Fill,
    manager::Oms,
    order::{New, Order},
    portfolio::Portfolio,
    protocol::{ExecEvent, Request},
    rms::NaiveRms,
};
use tradeprim::{Side, currency::Currency, position::Position, price::Price, quantity::Quantity};

/// 200ms
const LATENCY: i64 = 200_000_000;

/// Always of SPY, the only product here.
#[derive(Debug)]
struct Quote {
    at: Timestamp,
    bid: Price,
    ask: Price,
}

impl HasTimestamp for Quote {
    fn timestamp(&self) -> Timestamp {
        self.at
    }
}

impl HasEnd for Quote {
    fn end(&self) -> Timestamp {
        self.at
    }
}

/// Acks an order after [`LATENCY`], then fills it on the next quote: a buy at the ask, a sell at
/// the bid.
#[derive(Default)]
struct CrossesTheSpread {
    /// With the time each is acked at.
    orders: Vec<(i64, Order<New>)>,
}

impl Executor<Quote> for CrossesTheSpread {
    fn on_event(&mut self, event: &Event<Quote>, scheduler: &mut Scheduler<'_, Quote>) {
        let Kind::MarketData(quote) = event.kind() else {
            return;
        };
        for (_, order) in self
            .orders
            .extract_if(.., |(acked, _)| *acked <= event.ts())
        {
            let price = match order.side() {
                Side::Buy => quote.ask,
                Side::Sell => quote.bid,
            };
            let fill = Fill::new(
                order.order_id(),
                quote.at,
                order.instrument(),
                order.side(),
                order.quantity(),
                price,
            );
            scheduler.push(event.ts(), Kind::Exec(ExecEvent::Fill(fill)));
        }
    }

    fn on_request(
        &mut self,
        timestamp: i64,
        request: Request,
        scheduler: &mut Scheduler<'_, Quote>,
    ) {
        if let Request::SendOrder(order) = request {
            let acked = timestamp + LATENCY;
            self.orders.push((acked, order));
            scheduler.push(acked, Kind::Exec(ExecEvent::Ack(order.order_id())));
        }
    }
}

/// Wants 1 lot from the first quote and none from the third, and writes down what it sees.
struct InAndOut {
    quotes: usize,
    desired: HashMap<Instrument, Desired>,
    seen: Vec<String>,
}

impl Traded<Quote> for InAndOut {
    fn desired(&self) -> &HashMap<Instrument, Desired> {
        &self.desired
    }

    fn on_market_data(&mut self, quote: &Quote, _pf: &Portfolio, _timers: &mut Timers) {
        self.quotes += 1;
        let want = if self.quotes < 3 {
            Position::Long(Quantity::ONE.non_zero().expect("one is non-zero"))
        } else {
            Position::Flat
        };
        self.desired
            .entry(spy())
            .or_default()
            .set_desired_position(want);
        self.seen.push(format!("quote {}/{}", quote.bid, quote.ask));
    }

    fn on_fill(&mut self, fill: &Fill, _pf: &Portfolio, _timers: &mut Timers) {
        self.seen
            .push(format!("fill {:?} @ {}", fill.side(), fill.price()));
    }
}

fn spy() -> Instrument {
    Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).expect("valid asset"),
        Asset::new("USD", AssetClass::Currency).expect("valid asset"),
        Mic::arcx(),
        Currency::usd().into(),
    ))
}

/// One quote a second.
fn quotes(prices: &[[&str; 2]]) -> Vec<Result<Quote, !>> {
    prices
        .iter()
        .zip(1..)
        .map(|([bid, ask], second)| {
            Ok(Quote {
                at: Timestamp::from_second(second).expect("valid timestamp"),
                bid: Price::from_str_unchecked(bid),
                ask: Price::from_str_unchecked(ask),
            })
        })
        .collect()
}

#[test]
fn buys_at_the_ask_and_sells_at_the_bid() {
    let md = quotes(&[
        ["100.01", "100.02"],
        ["100.11", "100.13"],
        ["100.21", "100.24"],
        ["100.31", "100.35"],
    ]);
    let mut strategy = InAndOut {
        quotes: 0,
        desired: HashMap::new(),
        seen: Vec::new(),
    };
    let (_, pf) = run(
        &mut SimQueue::new(md.into_iter(), CrossesTheSpread::default()),
        &mut strategy,
        Oms::default(),
        Portfolio::new(),
        &NaiveRms,
        &SimClock::new(),
    );

    assert_eq!(
        strategy.seen,
        [
            "quote 100.01/100.02",
            "quote 100.11/100.13",
            "fill Buy @ 100.13",
            "quote 100.21/100.24",
            "quote 100.31/100.35",
            "fill Sell @ 100.31",
        ]
    );
    assert_eq!(pf.position(&spy()), Position::Flat);
}
