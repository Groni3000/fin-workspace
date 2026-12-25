//! [`Ohlcv`]: a plain candle, raw straightforward implementation to reuse in code here and there.

use std::ops::Range;

use jiff::Timestamp;
use tradeprim::{price::Price, volume::Volume};

use crate::{Candle, HasEnd, HasLastPrice, HasTimestamp, HasVolume};

/// A candle: open, high, low, close and volume from `ts` up to, but not including, `end`.
///
/// Nothing is checked: a `low` above the `open`, or an `end` before `ts`, is stored as given.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ohlcv {
    ts: Timestamp,
    end: Timestamp,
    open: Price,
    high: Price,
    low: Price,
    close: Price,
    volume: Volume,
}

impl Ohlcv {
    /// `span`: from the candle's open to the first moment after it.
    pub fn new(
        span: Range<Timestamp>,
        open: Price,
        high: Price,
        low: Price,
        close: Price,
        volume: Volume,
    ) -> Self {
        Self {
            ts: span.start,
            end: span.end,
            open,
            high,
            low,
            close,
            volume,
        }
    }

    /// Starts a candle over `span` from its first record.
    pub fn seed<C: Candle + HasVolume>(span: Range<Timestamp>, first: &C) -> Self {
        Self::new(
            span,
            first.open(),
            first.high(),
            first.low(),
            first.close(),
            first.volume(),
        )
    }

    /// Grows the candle by a later record: the highest high, the lowest low, the record's close,
    /// the volumes added. The open, `ts` and `end` stay.
    ///
    /// Records must come in time order and belong to this candle's interval. `merge` checks
    /// neither: deciding which records make a candle is the aggregator's job.
    pub fn merge<C: Candle + HasVolume>(&mut self, next: &C) {
        self.high = self.high.max(next.high());
        self.low = self.low.min(next.low());
        self.close = next.close();
        self.volume += next.volume();
    }
}

impl HasTimestamp for Ohlcv {
    fn timestamp(&self) -> Timestamp {
        self.ts
    }
}

impl HasEnd for Ohlcv {
    fn end(&self) -> Timestamp {
        self.end
    }
}

/// The close: the latest price the candle knows.
impl HasLastPrice for Ohlcv {
    fn last_price(&self) -> Price {
        self.close
    }
}

impl Candle for Ohlcv {
    fn open(&self) -> Price {
        self.open
    }
    fn high(&self) -> Price {
        self.high
    }
    fn low(&self) -> Price {
        self.low
    }
    fn close(&self) -> Price {
        self.close
    }
}

impl HasVolume for Ohlcv {
    fn volume(&self) -> Volume {
        self.volume
    }
}

#[cfg(test)]
mod tests;
