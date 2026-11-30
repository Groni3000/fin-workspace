//! What `BinanceRms` logs. In its own test binary: see `log_lines`.

mod log_lines;

use binance_example::instruments;
use binance_example::rms::BinanceRms;
use oms::portfolio::Portfolio;
use oms::rms::{NaiveRms, Rms};
use tradeprim::position::{NonZeroQuantity, Position};

fn qty(q: &str) -> NonZeroQuantity {
    NonZeroQuantity::new(q.parse().unwrap()).unwrap()
}

/// Logged as it starts and as it stops, not on every event: the OMS asks on each one.
#[test]
fn a_short_wish_is_logged_as_it_starts_and_stops() {
    let rms = BinanceRms::new(NaiveRms, instruments::all().to_vec());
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
