use jiff::Timestamp;
use tradeprim::{price::Price, volume::Volume};

use super::*;

fn at(minute: i64) -> Timestamp {
    Timestamp::from_second(minute * 60).expect("valid timestamp")
}

/// Over the minutes from `span.start` to `span.end`.
fn candle(span: Range<i64>, [o, h, l, c]: [&str; 4], volume: u64) -> Ohlcv {
    let p = Price::from_str_unchecked;
    Ohlcv::new(
        at(span.start)..at(span.end),
        p(o),
        p(h),
        p(l),
        p(c),
        Volume::from_units(volume),
    )
}

/// The second record sets a new high and low, the third sets neither: the candle keeps the
/// extremes, not the latest values. It still ends when it was meant to, not with the last
/// record.
#[test]
fn merge_keeps_open_end_and_extremes_takes_the_last_close_and_adds_volume() {
    let mut five_minutes = Ohlcv::seed(at(0)..at(5), &candle(1..2, ["100", "101", "99", "100"], 3));
    five_minutes.merge(&candle(2..3, ["100", "104", "97", "103"], 5));
    five_minutes.merge(&candle(3..4, ["103", "103", "102", "102"], 2));

    assert_eq!(five_minutes, candle(0..5, ["100", "104", "97", "102"], 10));
}
