pub mod formats;
pub mod strats_impl;

use jiff::{
    Timestamp,
    civil::{Date, DateTime},
    tz::{AmbiguousOffset, Offset, TimeZone},
};

use mdata::{Candle, MarketData};

/// === PROCESS MARKET DATA
pub fn process_md<T>(market_data: &mut T) -> Result<(u64, Option<T::Record>), T::Error>
where
    T: MarketData,
    T::Record: Candle,
{
    let mut lines: u64 = 0;
    let mut last: Option<T::Record> = None;

    while let Some(Ok(record)) = market_data.next() {
        lines += 1;
        last = Some(record);
        if lines.is_multiple_of(1_000) {
            println!("Processed {lines} lines\nLast processed line {last:?}");
        }
    }

    Ok((lines, last))
}

// TODO: OffsetCache should have tests... A lot of tests...

/// Instead of looking up the time zone for every record,
/// we cache the day's fixed offset and use it.
///
/// Each day we take `(day_start, day_end)` and check offsets.
/// - If they are the same - use the cached offset.
/// - If they are different - recompute offset for each record for this day.
///
/// In such way we avoid redundant lookups to two days per year.
pub struct OffsetCache {
    date: Option<Date>,
    offset: Offset,
    /// If this day is not a transition day - use the cached offset
    /// else - look up the offset for each record during this day.
    constant_day: bool,
}

impl OffsetCache {
    pub fn new() -> Self {
        Self {
            date: None,
            offset: Offset::UTC,
            constant_day: false,
        }
    }

    /// Convert to UTC, using the cached offset during `constant_day`
    pub fn to_utc(&mut self, local: DateTime, tz: &TimeZone) -> Timestamp {
        let date = local.date();

        if self.date != Some(date) {
            // New day: take both ends, check their offsets.
            let off_start = Self::lookup(tz, date.at(0, 0, 0, 0));
            let off_end = Self::lookup(tz, date.at(23, 59, 59, 0));

            self.date = Some(date);
            self.constant_day = off_start == off_end;
            self.offset = off_start;
        }

        if self.constant_day {
            // Apply the fixed offset
            self.offset
                .to_timestamp(local)
                .expect("a local time in range")
        } else {
            // Transition day: full, correct lookup for this row.
            let ts = tz.to_ambiguous_timestamp(local);
            match ts.offset() {
                AmbiguousOffset::Gap { .. } => {
                    panic!("Non existent local time {local} for timezone {tz:?}");
                }
                AmbiguousOffset::Unambiguous { .. } | AmbiguousOffset::Fold { .. } => {
                    ts.earlier().expect("a local time in range")
                }
            }
        }
    }

    /// The offset in effect at `local`.
    fn lookup(tz: &TimeZone, local: DateTime) -> Offset {
        match tz.to_ambiguous_timestamp(local).offset() {
            AmbiguousOffset::Unambiguous { offset } => offset,
            AmbiguousOffset::Gap { .. } | AmbiguousOffset::Fold { .. } => {
                panic!("midnight/end-of-day is never a DST transition for exchange zones")
            }
        }
    }
}

impl Default for OffsetCache {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {}
