//! The instruments the bins trade. Written by hand from Binance's filters
//! (`GET /api/v3/exchangeInfo`) for offline use; a live run takes them from Binance at startup
//! ([`refresh`]).

use std::collections::BTreeMap;
use std::fmt::{self, Display};
use std::sync::LazyLock;

use binance_sdk::spot::rest_api::RestApi;
use http::Method;
use instrid::prelude::{Asset, Crypto, Instrument, Mic};
use instrid::spec::{InvalidSpecification, Spec, Specification};
use instrid::symbols::SymbolTable;
use serde::Deserialize;
use tradeprim::currency::Currency;
use tradeprim::price::Price;
use tradeprim::quantity::{QtyStep, Quantity};
use tradeprim::quote_notional::QuoteNotional;

use crate::orders::BoxError;
use crate::user_stream::{ParseError, decimal, invalid};

/// An instrument with its Binance symbol and specification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Listed {
    /// What the API calls it, e.g. `BTCUSDT`.
    pub symbol: &'static str,
    pub instrument: Instrument,
    /// The max quantity is the smaller of `LOT_SIZE`'s and `MARKET_LOT_SIZE`'s: we send market
    /// orders only, and both apply to them. Binance recomputes `MARKET_LOT_SIZE`'s (on demo,
    /// BTCUSDT went from 162.89 to 159.69 between two reads); we read it at startup only.
    pub spec: Specification,
    /// The least a market order may be worth, in the quote asset (`NOTIONAL`). Binance checks it
    /// against the average price of the last few minutes. Zero when written by hand.
    pub min_notional: QuoteNotional,
}

pub fn btc_usdt() -> Listed {
    spot(
        "BTCUSDT",
        crypto("BTC"),
        crypto("USDT"),
        "0.01",
        "0.00001",
        "9000",
    )
}

pub fn eth_usdt() -> Listed {
    spot(
        "ETHUSDT",
        crypto("ETH"),
        crypto("USDT"),
        "0.01",
        "0.0001",
        "9000",
    )
}

pub fn bnb_usdt() -> Listed {
    spot(
        "BNBUSDT",
        crypto("BNB"),
        crypto("USDT"),
        "0.01",
        "0.001",
        "900000",
    )
}

/// Settles in a fiat currency.
pub fn btc_eur() -> Listed {
    spot(
        "BTCEUR",
        crypto("BTC"),
        Currency::eur().into(),
        "0.01",
        "0.00001",
        "9000",
    )
}

pub fn all() -> [Listed; 4] {
    [btc_usdt(), eth_usdt(), bnb_usdt(), btc_eur()]
}

/// The listed instruments by their Binance symbols. The market data and the gateway name them
/// alike, and Binance's prices are in our units, so one table serves both.
pub fn symbols() -> &'static SymbolTable {
    static TABLE: LazyLock<SymbolTable> = LazyLock::new(|| {
        let mut table = SymbolTable::new();
        for listed in all() {
            table
                .insert(listed.instrument, listed.symbol)
                .expect("each symbol is listed once");
        }
        table
    });
    &TABLE
}

/// The listed instrument with this Binance symbol.
pub fn by_symbol(symbol: &str) -> Option<Listed> {
    all().into_iter().find(|listed| listed.symbol == symbol)
}

fn crypto(name: &str) -> Asset {
    Asset::crypto(name).expect("a short ASCII name")
}

/// A spot pair on Binance (no MIC). One tick of price is worth one tick of the quote, and the
/// minimum quantity is the step (`LOT_SIZE`'s `minQty == stepSize` for every pair here).
fn spot(
    symbol: &'static str,
    base: Asset,
    quote: Asset,
    tick: &str,
    step: &str,
    max: &str,
) -> Listed {
    let tick = Price::from_str_unchecked(tick);
    let step = Quantity::from_str_unchecked(step);
    let instrument = Crypto::new(base, quote, Mic::xxxx())
        .expect("one side is crypto")
        .into();
    let spec = Specification::new(
        tick,
        (tick, quote),
        step,
        Quantity::from_str_unchecked(max),
        QtyStep::new(step).expect("a positive step"),
    )
    .expect("a valid specification");
    Listed {
        symbol,
        instrument,
        spec,
        min_notional: QuoteNotional::ZERO,
    }
}

/// `ours` as Binance lists them now, from one `exchangeInfo` request for their symbols.
pub async fn refresh(client: &RestApi, ours: &[Listed]) -> Result<Vec<Listed>, BoxError> {
    let symbols: Vec<&str> = ours.iter().map(|listed| listed.symbol).collect();
    let query = BTreeMap::from([("symbols".to_string(), serde_json::json!(symbols))]);
    let info: ExchangeInfo = client
        .send_request("/api/v3/exchangeInfo", Method::GET, query, BTreeMap::new())
        .await?
        .data()
        .await?;
    Ok(from_exchange_info(&info, ours)?)
}

/// `ours` with Binance's values. A value that differs from ours is logged, and Binance's is
/// used. Fails if a symbol is missing, isn't trading, or lacks a filter we read.
pub fn from_exchange_info(
    info: &ExchangeInfo,
    ours: &[Listed],
) -> Result<Vec<Listed>, ListingError> {
    ours.iter().map(|listed| listing(info, listed)).collect()
}

fn listing(info: &ExchangeInfo, listed: &Listed) -> Result<Listed, ListingError> {
    let symbol = listed.symbol;
    let found = info
        .symbols
        .iter()
        .find(|s| s.symbol == symbol)
        .ok_or(ListingError::NotInAnswer(symbol))?;
    if found.status != "TRADING" {
        return Err(ListingError::NotTrading {
            symbol,
            status: found.status.clone(),
        });
    }
    let (mut price, mut lot, mut market, mut notional) = (None, None, None, None);
    for filter in &found.filters {
        match filter {
            Filter::Price { .. } => price = Some(filter),
            Filter::Lot { .. } => lot = Some(filter),
            Filter::MarketLot { .. } => market = Some(filter),
            Filter::Notional { .. } => notional = Some(filter),
            Filter::Other => {}
        }
    }
    let missing = |filter| ListingError::NoFilter { symbol, filter };
    let value = |error| ListingError::Value { symbol, error };
    let Some(Filter::Price { tick_size }) = price else {
        return Err(missing("PRICE_FILTER"));
    };
    let Some(Filter::Lot {
        min_qty,
        max_qty,
        step_size,
    }) = lot
    else {
        return Err(missing("LOT_SIZE"));
    };
    let Some(Filter::MarketLot {
        max_qty: market_max,
    }) = market
    else {
        return Err(missing("MARKET_LOT_SIZE"));
    };
    let Some(Filter::Notional {
        min_notional,
        apply_min_to_market,
    }) = notional
    else {
        return Err(missing("NOTIONAL"));
    };

    let tick: Price = decimal("tickSize", tick_size).map_err(value)?;
    let min: Quantity = decimal("minQty", min_qty).map_err(value)?;
    let max: Quantity = decimal("maxQty", max_qty).map_err(value)?;
    let step: Quantity = decimal("stepSize", step_size).map_err(value)?;
    let market_max: Quantity = decimal("maxQty", market_max).map_err(value)?;
    let min_notional = if *apply_min_to_market {
        decimal("minNotional", min_notional).map_err(value)?
    } else {
        QuoteNotional::ZERO
    };

    let hand = &listed.spec;
    differs(symbol, "tickSize", tick, hand.tick_size_price());
    differs(symbol, "minQty", min, hand.min_quantity());
    differs(symbol, "maxQty", max, hand.max_quantity());
    differs(symbol, "stepSize", step, hand.step_qty().step());

    let step = QtyStep::new(step).ok_or_else(|| value(invalid("stepSize", step_size.clone())))?;
    let quote = hand.tick_size_settlement().1;
    let spec = Specification::new(tick, (tick, quote), min, max.min(market_max), step)
        .map_err(|error| ListingError::Spec { symbol, error })?;
    Ok(Listed {
        symbol,
        instrument: listed.instrument,
        spec,
        min_notional,
    })
}

fn differs<T: PartialEq + Display>(symbol: &str, filter: &str, binance: T, ours: T) {
    if binance != ours {
        tracing::warn!(symbol, filter, %binance, %ours, "Binance's value differs from ours, using Binance's");
    }
}

/// The part of `exchangeInfo` we read. Other filters are skipped, so one that Binance adds
/// later doesn't stop us (the SDK's type has no place for it and fails the whole answer).
#[derive(Debug, Deserialize)]
pub struct ExchangeInfo {
    symbols: Vec<SymbolInfo>,
}

#[derive(Debug, Deserialize)]
struct SymbolInfo {
    symbol: String,
    status: String,
    filters: Vec<Filter>,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "filterType")]
enum Filter {
    #[serde(rename = "PRICE_FILTER", rename_all = "camelCase")]
    Price { tick_size: String },
    #[serde(rename = "LOT_SIZE", rename_all = "camelCase")]
    Lot {
        min_qty: String,
        max_qty: String,
        step_size: String,
    },
    /// Its `minQty` and `stepSize` are 0 for our symbols: `LOT_SIZE`'s apply.
    #[serde(rename = "MARKET_LOT_SIZE", rename_all = "camelCase")]
    MarketLot { max_qty: String },
    #[serde(rename = "NOTIONAL", rename_all = "camelCase")]
    Notional {
        min_notional: String,
        apply_min_to_market: bool,
    },
    #[serde(other)]
    Other,
}

#[derive(Debug)]
pub enum ListingError {
    NotInAnswer(&'static str),
    NotTrading {
        symbol: &'static str,
        status: String,
    },
    NoFilter {
        symbol: &'static str,
        filter: &'static str,
    },
    Value {
        symbol: &'static str,
        error: ParseError,
    },
    Spec {
        symbol: &'static str,
        error: InvalidSpecification,
    },
}

impl Display for ListingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotInAnswer(symbol) => write!(f, "{symbol}: not in Binance's answer"),
            Self::NotTrading { symbol, status } => write!(f, "{symbol}: not trading ({status})"),
            Self::NoFilter { symbol, filter } => write!(f, "{symbol}: no {filter} filter"),
            Self::Value { symbol, error } => write!(f, "{symbol}: {error}"),
            Self::Spec { symbol, error } => write!(f, "{symbol}: {error}"),
        }
    }
}

impl std::error::Error for ListingError {}

#[cfg(test)]
mod tests {
    use instrid::prelude::TradedInstrument;
    use instrid::spec::{PointValue, Spec};

    use super::*;

    /// Catches a symbol that doesn't match its assets, e.g. `ETHUSDT` built from BTC.
    #[test]
    fn each_symbol_is_its_base_and_quote() {
        for listed in all() {
            let i = listed.instrument;
            assert_eq!(
                listed.symbol,
                format!("{}{}", i.base().name(), i.price_quotation().name())
            );
        }
    }

    #[test]
    fn btc_eur() {
        let listed = super::btc_eur();
        assert_eq!(
            listed.instrument.to_string(),
            "Crypto:Crypto|BTC/Currency|EUR@XXXX"
        );
        assert_eq!(
            listed.instrument.settlement(),
            &Asset::currency(Currency::eur())
        );
        assert_eq!(listed.spec.point_value(), PointValue::ONE);
        assert!(
            listed
                .spec
                .is_qty_valid(Quantity::from_str_unchecked("0.00006"))
        );
        assert!(
            !listed
                .spec
                .is_qty_valid(Quantity::from_str_unchecked("0.000005"))
        );
    }

    #[test]
    fn by_symbol_finds_a_listed_one() {
        assert_eq!(by_symbol("ETHUSDT"), Some(eth_usdt()));
        assert_eq!(by_symbol("XRPUSDT"), None);
    }
}
