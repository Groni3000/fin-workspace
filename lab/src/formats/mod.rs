#[cfg(feature = "kafka")]
pub mod custom;
#[cfg(feature = "kafka")]
pub mod merged_custom_kafka;
#[cfg(feature = "kafka")]
use jiff::SignedDuration;
#[cfg(feature = "kafka")]
use serde::{Deserialize, Deserializer};
#[cfg(feature = "kafka")]
use tradeprim::price::Price;

#[cfg(feature = "kafka")]
pub fn de_price_f64<'de, D: Deserializer<'de>>(d: D) -> Result<Price, D::Error> {
    let v = f64::deserialize(d)?;
    Price::try_from(v).map_err(serde::de::Error::custom)
}

/// What a Databento candle message says it is. Any other schema fails to parse.
#[cfg(feature = "kafka")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
pub enum Schema {
    #[serde(rename = "ohlcv-1s")]
    Ohlcv1s,
    #[serde(rename = "ohlcv-1m")]
    Ohlcv1m,
}

#[cfg(feature = "kafka")]
impl Schema {
    pub fn candle_len(self) -> SignedDuration {
        match self {
            Schema::Ohlcv1s => SignedDuration::from_secs(1),
            Schema::Ohlcv1m => SignedDuration::from_mins(1),
        }
    }
}
