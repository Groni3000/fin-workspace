//! The order protocol between the trading side (strategy, OMS) and an executor:
//! [`Request`]s going out, [`ExecEvent`]s coming back. No market data here, so
//! nothing in it is generic over a record type.

use std::fmt::{self, Display};
use std::time::Duration;

use instrid::instruments::Instrument;

use crate::{
    OrderId,
    fill::Fill,
    order::{New, Order, OrderType},
};

/// What an executor reports about an order.
#[derive(Debug)]
pub enum ExecEvent {
    Ack(OrderId),
    Fill(Fill),
    Reject(OrderId, RejectReason),
    /// `true` if the order was cancelled, `false` if it was already gone (filled,
    /// cancelled or never known).
    CancelResponse(OrderId, bool),
    Expired(Instrument, OrderId),
}

impl ExecEvent {
    /// The order this event is about. Every event is about exactly one order.
    pub fn order_id(&self) -> OrderId {
        match self {
            ExecEvent::Ack(id)
            | ExecEvent::Reject(id, _)
            | ExecEvent::CancelResponse(id, _)
            | ExecEvent::Expired(_, id) => *id,
            ExecEvent::Fill(fill) => fill.order_id(),
        }
    }
}

#[derive(Debug)]
pub enum RejectReason {
    UnsupportedOrderType(OrderType),
    DuplicateOrderId,
    /// The venue takes no orders for the instrument now: the session is over, a break, a
    /// holiday. The OMS waits and tries again as after any reject; whoever knows when the
    /// venue will take orders again can have it wait for that
    /// ([`Oms::on_market_closed`](crate::manager::Oms::on_market_closed)).
    OutOfTradingHours,
    /// Free text for a live trading.
    Venue(String),
}

impl Display for RejectReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedOrderType(order_type) => {
                write!(f, "unsupported order type {order_type:?}")
            }
            Self::DuplicateOrderId => write!(f, "duplicate order id"),
            Self::OutOfTradingHours => write!(f, "out of trading hours"),
            Self::Venue(text) => write!(f, "{text}"),
        }
    }
}

/// What the trading side asks an executor to do.
#[derive(Debug)]
pub enum Request {
    SendOrder(Order<New>),
    CancelOrder(Instrument, OrderId),
    /// Comes due `after` from now. Starting a timer that is already pending replaces it.
    StartTimer(Timer, Duration),
    Snapshot,
}

/// Whose timer it is, and which one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Timer {
    /// The strategy's own; it numbers them itself.
    Strategy(u32),
    /// The OMS's: no new order for this instrument until it comes due.
    Backoff(Instrument),
}

/// Anything that accepts [`Request`]s: an event queue, or a mock that only
/// records what was sent.
pub trait RequestSink {
    fn submit(&mut self, req: Request);
}

#[cfg(test)]
mod tests;
