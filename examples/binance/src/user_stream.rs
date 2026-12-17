//! User data stream messages (the WebSocket API's signed subscription) into execution events.
//!
//! The stream reports every order of the account, whoever placed it, and its balances:
//!
//! ```text
//! {"subscriptionId":0,"event":{"e":"executionReport","s":"BTCUSDT","c":"<client id>","x":"TRADE",…}}
//! {"subscriptionId":0,"event":{"e":"outboundAccountPosition",…}}
//! {"id":"…","status":200,"result":{"subscriptionId":0},…}
//! ```
//!
//! An order Binance turns down at the request (a filter, the balance) never shows up here.

use std::fmt::{self, Display};

use jiff::Timestamp;
use oms::OrderId;
use oms::fill::Fill;
use oms::protocol::{ExecEvent, RejectReason};
use oms::symbols::VenueSymbols;
use serde::Deserialize;
use tradeprim::Side;
use tradeprim::decimal::ParseDecimalError;
use tradeprim::position::NonZeroQuantity;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;

#[derive(Debug)]
pub enum Update {
    /// One of our orders was accepted (`NEW`), turned down (`REJECTED`) or expired (`EXPIRED`),
    /// `at` Binance's transaction time (`T`).
    Exec { event: ExecEvent, at: Timestamp },
    /// One of our orders traded. `order_filled`: nothing of it is left (`X` is `FILLED`).
    Fill { trade: Trade, order_filled: bool },
    /// An order that isn't ours: its client id is not an [`OrderId`] (placed in Binance's app,
    /// say).
    Foreign { client_id: String },
    /// The subscription has ended (`eventStreamTerminated`, as after an unsubscribe): nothing
    /// more comes on this connection.
    Terminated,
    /// Binance will close this connection soon (`serverShutdown`). Its shape comes from the
    /// SDK, which watches for it; not seen for real.
    ServerShutdown,
    /// Some of the account's balances changed (`outboundAccountPosition`, after each trade): the
    /// free amount of each that did.
    Balances(Vec<Free>),
    /// Anything else: replies to requests.
    Other,
}

/// How much of an asset is free, by Binance's name for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Free {
    pub asset: String,
    pub amount: Quantity,
}

/// One trade of one of our orders, as the stream and REST (`myTrades`) both report it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trade {
    /// Binance's trade id, the same in both: a trade seen twice is one trade.
    pub id: i64,
    pub fill: Fill,
    /// Not part of the fill: paid in BNB, it leaves the position alone; taken from the bought
    /// asset, it doesn't.
    pub fee: Fee,
}

/// A trade's fee, as Binance wrote it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fee {
    pub amount: String,
    pub asset: String,
}

#[derive(Debug)]
pub enum ParseError {
    Json(serde_json::Error),
    /// The naming given to [`parse`] has no instrument for the symbol.
    UnknownSymbol(String),
    Decimal {
        field: &'static str,
        value: String,
        error: ParseDecimalError,
    },
    Time {
        field: &'static str,
        millis: i64,
    },
    /// A field Binance left out.
    Missing(&'static str),
    /// A field that parses but makes no sense: an unknown side, a trade of nothing.
    Invalid {
        field: &'static str,
        value: String,
    },
    /// An execution type we don't turn into an event yet (`CANCELED`, `TRADE_PREVENTION`, …).
    Unhandled {
        execution: String,
        client_id: String,
    },
}

impl Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::Json(e) => write!(f, "invalid JSON: {e}"),
            ParseError::UnknownSymbol(s) => write!(f, "symbol {s} is not listed"),
            ParseError::Decimal {
                field,
                value,
                error,
            } => write!(f, "field {field}: {value:?}: {error}"),
            ParseError::Time { field, millis } => {
                write!(f, "field {field}: {millis} ms is not a valid time")
            }
            ParseError::Missing(field) => write!(f, "field {field} is missing"),
            ParseError::Invalid { field, value } => write!(f, "field {field}: {value:?}"),
            ParseError::Unhandled {
                execution,
                client_id,
            } => write!(
                f,
                "execution type {execution} of order {client_id} is not handled"
            ),
        }
    }
}

impl std::error::Error for ParseError {}

#[derive(Deserialize)]
struct Envelope {
    event: Option<Event>,
}

#[derive(Deserialize)]
#[serde(tag = "e")]
enum Event {
    #[serde(rename = "executionReport")]
    Execution(Box<Report>),
    #[serde(rename = "eventStreamTerminated")]
    Terminated,
    #[serde(rename = "serverShutdown")]
    ServerShutdown,
    #[serde(rename = "outboundAccountPosition")]
    Balances {
        #[serde(rename = "B")]
        balances: Vec<RawBalance>,
    },
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct RawBalance {
    a: String,
    f: String,
}

#[derive(Deserialize)]
struct Report {
    s: String,
    /// The client order id.
    c: String,
    #[serde(rename = "S")]
    side: String,
    /// The execution type: what just happened.
    x: String,
    /// The order's status after it.
    #[serde(rename = "X")]
    status: String,
    /// The reject reason, `NONE` unless rejected.
    r: String,
    /// The last trade's quantity.
    l: String,
    /// The last trade's price.
    #[serde(rename = "L")]
    last_price: String,
    /// The last trade's fee.
    n: String,
    /// The fee's asset, `null` until the order trades.
    #[serde(rename = "N")]
    fee_asset: Option<String>,
    /// The transaction time.
    #[serde(rename = "T")]
    time: i64,
    /// The trade id, `-1` until the order trades.
    t: i64,
}

/// Parses one message. Instruments are the ones `symbols` gives for the reports' symbols.
pub fn parse(raw: &str, symbols: &impl VenueSymbols<Name = String>) -> Result<Update, ParseError> {
    let envelope: Envelope = serde_json::from_str(raw).map_err(ParseError::Json)?;
    match envelope.event {
        Some(Event::Execution(report)) => execution(*report, symbols),
        Some(Event::Terminated) => Ok(Update::Terminated),
        Some(Event::ServerShutdown) => Ok(Update::ServerShutdown),
        Some(Event::Balances { balances }) => balances
            .into_iter()
            .map(|b| {
                Ok(Free {
                    amount: decimal("f", &b.f)?,
                    asset: b.a,
                })
            })
            .collect::<Result<_, _>>()
            .map(Update::Balances),
        Some(Event::Other) | None => Ok(Update::Other),
    }
}

fn execution(r: Report, symbols: &impl VenueSymbols<Name = String>) -> Result<Update, ParseError> {
    let Ok(order_id) = r.c.parse::<OrderId>() else {
        return Ok(Update::Foreign { client_id: r.c });
    };
    let instrument = symbols
        .instrument(&r.s)
        .ok_or(ParseError::UnknownSymbol(r.s))?;
    let event = match r.x.as_str() {
        "NEW" => ExecEvent::Ack(order_id),
        "REJECTED" => ExecEvent::Reject(order_id, RejectReason::Venue(r.r)),
        "EXPIRED" => ExecEvent::Expired(instrument, order_id),
        "TRADE" => {
            let fill = Fill::new(
                order_id,
                time("T", r.time)?,
                instrument,
                side("S", &r.side)?,
                non_zero("l", &r.l)?,
                decimal::<Price>("L", &r.last_price)?,
            );
            let asset = r
                .fee_asset
                .ok_or_else(|| invalid("N", "null".to_string()))?;
            let fee = Fee { amount: r.n, asset };
            let trade = Trade { id: r.t, fill, fee };
            let order_filled = r.status == "FILLED";
            return Ok(Update::Fill {
                trade,
                order_filled,
            });
        }
        _ => {
            return Err(ParseError::Unhandled {
                execution: r.x,
                client_id: r.c,
            });
        }
    };
    Ok(Update::Exec {
        event,
        at: time("T", r.time)?,
    })
}

pub(crate) fn invalid(field: &'static str, value: String) -> ParseError {
    ParseError::Invalid { field, value }
}

pub(crate) fn decimal<D: std::str::FromStr<Err = ParseDecimalError>>(
    field: &'static str,
    value: &str,
) -> Result<D, ParseError> {
    value.parse().map_err(|error| ParseError::Decimal {
        field,
        value: value.to_string(),
        error,
    })
}

pub(crate) fn time(field: &'static str, millis: i64) -> Result<Timestamp, ParseError> {
    Timestamp::from_millisecond(millis).map_err(|_| ParseError::Time { field, millis })
}

pub(crate) fn side(field: &'static str, value: &str) -> Result<Side, ParseError> {
    match value {
        "BUY" => Ok(Side::Buy),
        "SELL" => Ok(Side::Sell),
        _ => Err(invalid(field, value.to_string())),
    }
}

/// A traded quantity: zero is a trade of nothing.
pub(crate) fn non_zero(field: &'static str, value: &str) -> Result<NonZeroQuantity, ParseError> {
    let quantity: Quantity = decimal(field, value)?;
    NonZeroQuantity::new(quantity).ok_or_else(|| invalid(field, value.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruments;

    /// The recorded fill of a demo buy (`tests/fixtures/demo-user_stream-round_trip.jsonl`).
    const TRADE: &str = r#"{"subscriptionId":0,"event":{"e":"executionReport","E":1795711130230,"s":"BTCUSDT","c":"01a218b9-59f3-763a-8883-00e35b195ca4","S":"BUY","o":"MARKET","f":"GTC","q":"0.00010000","p":"0.00000000","P":"0.00000000","F":"0.00000000","g":-1,"C":"","x":"TRADE","X":"FILLED","r":"NONE","i":86468151613,"l":"0.00010000","z":"0.00010000","L":"60440.01000000","n":"0.00000010","N":"BTC","T":1795711130230,"t":356323120,"I":173852403415,"w":false,"m":false,"M":true,"O":1795711130230,"Z":"6.04400100","Y":"6.04400100","Q":"0.00000000","W":1795711130230,"V":"EXPIRE_MAKER"}}"#;
    const ID: &str = "01a218b9-59f3-763a-8883-00e35b195ca4";

    fn id() -> OrderId {
        ID.parse().expect("a UUID")
    }

    fn with_execution(x: &str) -> String {
        TRADE
            .replace(r#""x":"TRADE""#, &format!(r#""x":"{x}""#))
            .replace(r#""l":"0.00010000""#, r#""l":"0.00000000""#)
    }

    #[test]
    fn a_trade_is_a_fill_with_its_id_and_fee() {
        let Update::Fill {
            trade,
            order_filled: true,
        } = parse(TRADE, instruments::symbols()).expect("parses")
        else {
            panic!("expected a fill");
        };
        assert_eq!(
            trade,
            Trade {
                id: 356_323_120,
                fill: Fill::new(
                    id(),
                    Timestamp::from_millisecond(1_795_711_130_230).unwrap(),
                    instruments::btc_usdt().instrument,
                    Side::Buy,
                    NonZeroQuantity::new("0.0001".parse().unwrap()).unwrap(),
                    Price::from_str_unchecked("60440.01"),
                ),
                fee: Fee {
                    amount: "0.00000010".to_string(),
                    asset: "BTC".to_string()
                },
            }
        );
    }

    #[test]
    fn a_rejection_keeps_binances_reason() {
        let raw =
            with_execution("REJECTED").replace(r#""r":"NONE""#, r#""r":"INSUFFICIENT_BALANCES""#);
        let update = parse(&raw, instruments::symbols()).expect("parses");
        assert!(
            matches!(&update, Update::Exec { event: ExecEvent::Reject(o, RejectReason::Venue(r)), .. } if *o == id() && r == "INSUFFICIENT_BALANCES"),
            "{update:?}"
        );
    }

    #[test]
    fn an_expiry_names_the_instrument() {
        let update = parse(&with_execution("EXPIRED"), instruments::symbols()).expect("parses");
        assert!(
            matches!(&update, Update::Exec { event: ExecEvent::Expired(i, o), .. } if *i == instruments::btc_usdt().instrument && *o == id()),
            "{update:?}"
        );
    }

    #[test]
    fn an_order_placed_elsewhere_is_foreign() {
        let raw = TRADE.replace(ID, "web_3f1c0a");
        let update = parse(&raw, instruments::symbols()).expect("parses");
        assert!(
            matches!(&update, Update::Foreign { client_id } if client_id == "web_3f1c0a"),
            "{update:?}"
        );
    }

    #[test]
    fn an_unhandled_execution_type_is_an_error() {
        let error =
            parse(&with_execution("CANCELED"), instruments::symbols()).expect_err("not handled");
        assert_eq!(
            error.to_string(),
            "execution type CANCELED of order 01a218b9-59f3-763a-8883-00e35b195ca4 is not handled"
        );
    }

    #[test]
    fn a_trade_of_nothing_is_invalid() {
        let raw = TRADE.replace(r#""l":"0.00010000""#, r#""l":"0.00000000""#);
        let error = parse(&raw, instruments::symbols()).expect_err("invalid");
        assert_eq!(error.to_string(), r#"field l: "0.00000000""#);
    }

    #[test]
    fn the_end_of_the_subscription() {
        // Recorded on demo after an unsubscribe.
        let raw = r#"{"subscriptionId":0,"event":{"e":"eventStreamTerminated","E":1796046456631}}"#;
        assert!(matches!(
            parse(raw, instruments::symbols()).expect("parses"),
            Update::Terminated
        ));
    }

    #[test]
    fn a_server_shutdown() {
        let raw = r#"{"event":{"e":"serverShutdown"}}"#;
        assert!(matches!(
            parse(raw, instruments::symbols()).expect("parses"),
            Update::ServerShutdown
        ));
    }

    /// Recorded on demo after a buy (`tests/fixtures/demo-round_trip_2-user_stream.jsonl`).
    #[test]
    fn balances_changed() {
        let raw = r#"{"subscriptionId":0,"event":{"e":"outboundAccountPosition","E":1796064541050,"u":1796064541045,"B":[{"a":"BTC","f":"0.05005960","l":"0.00000000"},{"a":"BNB","f":"0.00000000","l":"0.00000000"},{"a":"USDT","f":"1963.22655644","l":"0.00000000"}]}}"#;
        let Update::Balances(free) = parse(raw, instruments::symbols()).expect("parses") else {
            panic!("not balances");
        };
        let shown: Vec<String> = free
            .iter()
            .map(|f| format!("{} {}", f.asset, f.amount))
            .collect();
        assert_eq!(shown, ["BTC 0.0500596", "BNB 0", "USDT 1963.22655644"]);
    }

    #[test]
    fn replies_are_other() {
        let raw = r#"{"id":"0949832961fa8b5453414cce57c21e33","status":200,"result":{"subscriptionId":0},"rateLimits":[]}"#;
        assert!(matches!(
            parse(raw, instruments::symbols()).expect("parses"),
            Update::Other
        ));
    }
}
