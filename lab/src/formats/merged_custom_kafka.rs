use crate::formats::{Schema, de_price_f64};
use jiff::Timestamp;
use mdata::{Candle, HasEnd, HasLastPrice, HasSymbol, HasTimestamp, HasVolume};
use serde::Deserialize;
use tradeprim::{price::Price, volume::Volume};

/// Custom candle used in internal kafka producer for topics like:
/// `md.db.GLBX.MDP3.<BASE_NAME>.FUT.merged.ohlcv-1s`, and `ohlcv-1m`
#[derive(Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct MergedCandle {
    #[serde(with = "jiff::fmt::serde::timestamp::nanosecond::required")]
    ts_event: Timestamp,
    symbol: String,
    #[serde(deserialize_with = "de_price_f64")]
    open: Price,
    #[serde(deserialize_with = "de_price_f64")]
    high: Price,
    #[serde(deserialize_with = "de_price_f64")]
    low: Price,
    #[serde(deserialize_with = "de_price_f64")]
    close: Price,
    volume: u64,
    #[serde(with = "jiff::fmt::serde::timestamp::nanosecond::required")]
    ts_ingest: Timestamp,
    schema: Schema,
}

impl HasTimestamp for MergedCandle {
    fn timestamp(&self) -> Timestamp {
        self.ts_event
    }
}

impl HasEnd for MergedCandle {
    fn end(&self) -> Timestamp {
        self.ts_event + self.schema.candle_len()
    }
}

impl HasSymbol for MergedCandle {
    fn symbol(&self) -> &str {
        &self.symbol
    }
}

impl HasLastPrice for MergedCandle {
    fn last_price(&self) -> Price {
        self.close
    }
}

impl Candle for MergedCandle {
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

/// The source reports whole contracts.
impl HasVolume for MergedCandle {
    fn volume(&self) -> Volume {
        Volume::from_units(self.volume)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A candle that opens at 2025-10-31 13:30 UTC, `schema` as given.
    fn parse(schema: &str) -> Result<MergedCandle, serde_json::Error> {
        serde_json::from_str(&format!(
            r#"{{"symbol": "LEG6", "dataset": "GLBX.MDP3", {schema} "ts_event": 1761917400000000000, "ts_ingest": 1782576494912852480, "time": "2025-10-31T13:30:00+00:00", "open": 230.0, "high": 230.225, "low": 229.75, "close": 229.775, "volume": 355, "source": "H"}}"#
        ))
    }

    #[test]
    fn a_candle_ends_as_its_schema_says() {
        let end = |schema| parse(schema).unwrap().end().to_string();
        assert_eq!(end(r#""schema": "ohlcv-1s","#), "2025-10-31T13:30:01Z");
        assert_eq!(end(r#""schema": "ohlcv-1m","#), "2025-10-31T13:31:00Z");
    }

    #[test]
    fn a_candle_of_an_unknown_length_is_refused() {
        assert!(parse(r#""schema": "ohlcv-1h","#).is_err());
        assert!(parse("").is_err());
    }
}
