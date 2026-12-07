//! What `BinanceRms` logs. In its own test binary: see `log_lines`.

mod log_lines;

use binance_example::instruments;
use binance_example::rms::{BinanceRms, Observed};
use foldhash::HashMap;
use oms::desired::Desired;
use oms::manager::Oms;
use oms::portfolio::Portfolio;
use oms::protocol::{Request, RequestSink};
use oms::rms::{NaiveRms, Rms};
use tradeprim::position::{NonZeroQuantity, Position};
use tradeprim::price::Price;

fn qty(q: &str) -> NonZeroQuantity {
    NonZeroQuantity::new(q.parse().unwrap()).unwrap()
}

/// Logged as it starts and as it stops, not on every event: the OMS asks on each one.
#[test]
fn a_short_wish_is_logged_as_it_starts_and_stops() {
    let rms = BinanceRms::new(
        NaiveRms,
        instruments::all().to_vec(),
        Observed::default(),
        None,
    );
    let btc = instruments::btc_usdt().instrument;
    let lines = log_lines::lines(|| {
        for want in [
            Position::Short(qty("0.001")),
            Position::Short(qty("0.002")),
            Position::Short(qty("0.001")),
            Position::Flat,
            Position::Long(qty("0.0001")),
            Position::Short(qty("0.001")),
        ] {
            rms.clamp_position(&btc, want, &Portfolio::new());
        }
    });
    assert_eq!(
        lines,
        [
            "WARN short wanted on spot, kept at zero",
            "INFO no longer wants short",
            "WARN short wanted on spot, kept at zero",
        ]
    );
}

/// Logged as it starts, as its reason changes and as it stops.
#[test]
fn refusals_are_logged_as_they_start_change_and_stop() {
    let btc = instruments::btc_usdt().instrument;
    let observed = Observed::default();
    let min = Some("0.01".parse().unwrap());
    // As Binance lists BTCUSDT: at least 5 USDT an order.
    let mut listed = instruments::all().to_vec();
    for listed in listed.iter_mut().filter(|l| l.instrument == btc) {
        listed.min_notional = "5".parse().unwrap();
    }
    let rms = BinanceRms::new(NaiveRms, listed, observed.clone(), min);
    let buy = || {
        let mut desired = Desired::new();
        desired.set_desired_position(Position::Long(qty("0.001")));
        let wanted = HashMap::from_iter([(btc, desired)]);
        let mut sink = Sent::default();
        Oms::default().reconcile(&wanted, &Portfolio::new(), &rms, &mut sink);
        sink.0.len()
    };
    let lines = log_lines::with_fields(|| {
        assert_eq!(buy(), 0);
        assert_eq!(buy(), 0);
        observed.set_bnb("0.01".parse().unwrap());
        assert_eq!(buy(), 0);
        observed.set_price(btc, Price::from_str_unchecked("1000"));
        assert_eq!(buy(), 0);
        observed.set_price(btc, Price::from_str_unchecked("58000"));
        assert_eq!(buy(), 1);
        assert_eq!(buy(), 1);
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("orders")).collect();
    assert_eq!(
        ours,
        [
            "ERROR orders refused: BNB below the minimum, a buy's fee would come out of what it buys (instrument=Crypto:Crypto|BTC/Crypto|USDT@XXXX, side=Buy, quantity=0.001, price=none, bnb=none)",
            "ERROR orders refused: no price seen yet (instrument=Crypto:Crypto|BTC/Crypto|USDT@XXXX, side=Buy, quantity=0.001, price=none, bnb=0.01)",
            "ERROR orders refused: worth less than the minimum notional (instrument=Crypto:Crypto|BTC/Crypto|USDT@XXXX, side=Buy, quantity=0.001, price=1000, bnb=0.01)",
            "INFO orders approved again (instrument=Crypto:Crypto|BTC/Crypto|USDT@XXXX)",
        ]
    );
}

#[derive(Default)]
struct Sent(Vec<Request>);

impl RequestSink for Sent {
    fn submit(&mut self, req: Request) {
        self.0.push(req);
    }
}

/// Halted, every order is refused, before anything else is judged; then approved again.
#[test]
fn halted_every_order_is_refused() {
    let btc = instruments::btc_usdt().instrument;
    let observed = Observed::default();
    observed.set_price(btc, Price::from_str_unchecked("58000"));
    let rms = BinanceRms::new(
        NaiveRms,
        instruments::all().to_vec(),
        observed.clone(),
        None,
    );
    let buy = || {
        let mut desired = Desired::new();
        desired.set_desired_position(Position::Long(qty("0.001")));
        let wanted = HashMap::from_iter([(btc, desired)]);
        let mut sink = Sent::default();
        Oms::default().reconcile(&wanted, &Portfolio::new(), &rms, &mut sink);
        sink.0.len()
    };
    let lines = log_lines::lines(|| {
        observed.set_halted(true);
        assert_eq!(buy(), 0);
        observed.set_halted(false);
        assert_eq!(buy(), 1);
    });
    let ours: Vec<&String> = lines.iter().filter(|l| l.contains("orders")).collect();
    assert_eq!(
        ours,
        [
            "ERROR orders refused: halted, no sign of life from Binance",
            "INFO orders approved again",
        ]
    );
}
