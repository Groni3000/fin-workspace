//! Our market orders on Binance: placed over REST, followed on the user data stream.
//!
//! [`Executor`] keeps the orders in flight and turns what Binance says about them into
//! [`ExecEvent`]s; it does no I/O. [`serve`] is Binance's side, on the bridge thread: it places
//! orders and looks them up.
//!
//! - An order goes out with `newOrderRespType=ACK`: the answer only says whether Binance took
//!   it. Its ack, fills and expiry come from the stream.
//! - Binance refusing the request (a 4xx answer) is a reject. An answer that doesn't say (none,
//!   or a 5xx) leaves the order in flight: if it was placed, the stream reports it.
//! - While the stream is down, orders are rejected: nothing would follow them.
//! - The stream doesn't resend what it missed. After each subscription but the first, every
//!   order in flight is looked up over REST and what is missing goes out. A trade is reported
//!   once, by its id, whichever way it came.

use std::collections::VecDeque;
use std::sync::mpsc::Sender;
use std::time::Duration;

use binance_sdk::errors::ConnectorError;
use binance_sdk::spot::rest_api::{
    NewOrderNewOrderRespTypeEnum, NewOrderParams, NewOrderSideEnum, NewOrderTypeEnum, RestApi,
};
use foldhash::{HashMap, HashMapExt, HashSet, HashSetExt};
use jiff::Timestamp;
use oms::OrderId;
use oms::order::{New, Order, OrderType};
use oms::protocol::{ExecEvent, RejectReason, Request};
use rust_decimal::Decimal;
use tokio::sync::mpsc::UnboundedReceiver;
use tradeprim::Side;

use crate::account::{self, OrderState};
use crate::instruments::{self, Listed};
use crate::orders::BoxError;
use crate::user_feed::UserEvent;
use crate::user_stream::{Trade, Update};

/// How many times a lookup is tried, and the wait after the first failure (it doubles).
const LOOKUP_ATTEMPTS: u32 = 3;
const LOOKUP_RETRY: Duration = Duration::from_secs(1);

/// What the executor asks Binance.
#[derive(Debug)]
pub enum ToVenue {
    /// A market order, with its [`OrderId`] as the client id.
    Place { order: Order<New>, listed: Listed },
    /// Where the order stands and its trades: the stream may have missed some of it.
    LookUp { listed: Listed, id: OrderId },
}

/// What Binance answered.
#[derive(Debug)]
pub enum Reply {
    Placed(OrderId),
    /// Binance read the request and turned it down: nothing was placed.
    Refused(OrderId, String),
    /// No answer, or one that doesn't say (a 5xx): the order may or may not have been placed.
    Unknown(OrderId, String),
    /// `None`: Binance doesn't know the order.
    LookedUp(OrderId, Result<Option<(OrderState, Vec<Trade>)>, String>),
}

/// What the executor has for the queue: events with their own time (ns), which the queue
/// clamps to its clock, and requests for Binance.
#[derive(Debug, Default)]
pub struct Out {
    pub events: VecDeque<(i64, ExecEvent)>,
    pub requests: Vec<ToVenue>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Placement {
    Sending,
    Placed,
    Unknown,
}

/// What the OMS doesn't know about an order: how to look it up and whether to.
#[derive(Debug)]
struct InFlight {
    listed: Listed,
    placement: Placement,
    /// [`Executor::subscriptions`] when it was sent: if it changes, the stream may have
    /// missed part of the order.
    sent_during: u64,
}

/// Our orders on Binance, from the request to their end.
#[derive(Debug, Default)]
pub struct Executor {
    /// Subscribed, and nothing since says otherwise.
    up: bool,
    /// How many times the stream has subscribed.
    subscriptions: u64,
    in_flight: HashMap<OrderId, InFlight>,
    seen_trades: HashSet<i64>,
}

impl Executor {
    pub fn new() -> Self {
        Self {
            up: false,
            subscriptions: 0,
            in_flight: HashMap::new(),
            seen_trades: HashSet::new(),
        }
    }

    /// Orders sent and not yet over.
    pub fn in_flight(&self) -> usize {
        self.in_flight.len()
    }

    /// A request of the OMS at `now` (ns).
    pub fn submit(&mut self, now: i64, request: Request, out: &mut Out) {
        let order = match request {
            Request::SendOrder(order) => order,
            // Only orders we turned down could be cancelled: market orders never are.
            Request::CancelOrder(_, id) => {
                out.events
                    .push_back((now, ExecEvent::CancelResponse(id, false)));
                return;
            }
            Request::Snapshot => return,
        };
        let id = order.order_id();
        let reject = |reason| (now, ExecEvent::Reject(id, reason));
        if *order.order_type() != OrderType::Market {
            let reason = RejectReason::UnsupportedOrderType(*order.order_type());
            out.events.push_back(reject(reason));
            return;
        }
        if self.in_flight.contains_key(&id) {
            out.events.push_back(reject(RejectReason::DuplicateOrderId));
            return;
        }
        if !self.up {
            let reason = "the user data stream is down: nothing would follow the order";
            out.events
                .push_back(reject(RejectReason::Venue(reason.to_string())));
            return;
        }
        let Some(listed) = instruments::all()
            .into_iter()
            .find(|l| l.instrument == order.instrument())
        else {
            let reason = format!("{} is not listed", order.instrument());
            out.events.push_back(reject(RejectReason::Venue(reason)));
            return;
        };
        self.in_flight.insert(
            id,
            InFlight {
                listed,
                placement: Placement::Sending,
                sent_during: self.subscriptions,
            },
        );
        out.requests.push(ToVenue::Place { order, listed });
    }

    /// An event of the user data feed. [`UserEvent::Invalid`] is the queue's to report.
    ///
    /// # Panics
    ///
    /// On [`UserEvent::Lost`]: without the stream, nothing follows our orders.
    pub fn on_user(&mut self, event: UserEvent, out: &mut Out) {
        match event {
            UserEvent::Subscribed => {
                self.up = true;
                self.subscriptions += 1;
                if self.subscriptions > 1 {
                    tracing::info!(
                        in_flight = self.in_flight.len(),
                        "subscribed again, looking up the orders in flight"
                    );
                    for (&id, order) in &self.in_flight {
                        let listed = order.listed;
                        out.requests.push(ToVenue::LookUp { listed, id });
                    }
                }
            }
            UserEvent::Reconnecting { reason, after } => {
                self.up = false;
                tracing::warn!(%reason, ?after, "user data stream reconnecting, orders refused meanwhile");
            }
            UserEvent::Lost { blind, reason } => {
                panic!(
                    "user data stream lost: not subscribed for {blind:?}; the last attempt: {reason}"
                )
            }
            UserEvent::Invalid { .. } => {}
            UserEvent::Update(update) => self.on_update(update, out),
        }
    }

    fn on_update(&mut self, update: Update, out: &mut Out) {
        match update {
            Update::Exec { event, at } => {
                let id = event.order_id();
                if !self.in_flight.contains_key(&id) {
                    tracing::warn!(order_id = %id, ?event, "an event of an order not in flight");
                    return;
                }
                if !matches!(event, ExecEvent::Ack(_)) {
                    self.in_flight.remove(&id);
                }
                out.events.push_back((nanos(at), event));
            }
            Update::Fill {
                trade,
                order_filled,
            } => self.on_trade(trade, order_filled, out),
            Update::Foreign { client_id } => {
                tracing::debug!(%client_id, "an order that isn't ours");
            }
            Update::Balances(_) | Update::Terminated | Update::ServerShutdown | Update::Other => {}
        }
    }

    /// Passes a trade on once, at its own time. `order_filled`: the order is over with it.
    ///
    /// We trade with BNB fees only: a fill must add exactly its quantity, and without BNB a
    /// buy's fee comes out of what it buys. A fee in anything else is logged.
    fn on_trade(&mut self, trade: Trade, order_filled: bool, out: &mut Out) {
        if !self.seen_trades.insert(trade.id) {
            return;
        }
        let id = trade.fill.order_id();
        if !self.in_flight.contains_key(&id) {
            tracing::warn!(order_id = %id, trade = trade.id, "a trade of an order not in flight");
            return;
        }
        if order_filled {
            self.in_flight.remove(&id);
        }
        let charged = trade
            .fee
            .amount
            .parse()
            .map_or(true, |fee: Decimal| !fee.is_zero());
        if charged && trade.fee.asset != "BNB" {
            tracing::warn!(
                order_id = %id,
                trade = trade.id,
                fee = %trade.fee.amount,
                asset = %trade.fee.asset,
                "a fee not paid in BNB: run with BNB fees only"
            );
        }
        let at = nanos(trade.fill.timestamp());
        out.events.push_back((at, ExecEvent::Fill(trade.fill)));
    }

    /// Binance's answer at `now` (ns).
    pub fn on_reply(&mut self, now: i64, reply: Reply, out: &mut Out) {
        match reply {
            Reply::Placed(id) => self.placed(id, Placement::Placed, out),
            Reply::Refused(id, why) => {
                if self.in_flight.remove(&id).is_some() {
                    let event = ExecEvent::Reject(id, RejectReason::Venue(why));
                    out.events.push_back((now, event));
                }
            }
            Reply::Unknown(id, why) => {
                tracing::error!(order_id = %id, %why, "placed or not: the stream will say if it was");
                self.placed(id, Placement::Unknown, out);
            }
            Reply::LookedUp(id, found) => self.looked_up(now, id, found, out),
        }
    }

    /// An order sent before the latest subscription may have been reported before it: looked up.
    fn placed(&mut self, id: OrderId, placement: Placement, out: &mut Out) {
        let Some(order) = self.in_flight.get_mut(&id) else {
            return;
        };
        order.placement = placement;
        if order.sent_during != self.subscriptions {
            let listed = order.listed;
            out.requests.push(ToVenue::LookUp { listed, id });
        }
    }

    fn looked_up(
        &mut self,
        now: i64,
        id: OrderId,
        found: Result<Option<(OrderState, Vec<Trade>)>, String>,
        out: &mut Out,
    ) {
        let Some(order) = self.in_flight.get_mut(&id) else {
            return;
        };
        let (state, mut trades) = match found {
            Ok(Some(found)) => found,
            Ok(None) if order.placement == Placement::Placed => {
                tracing::error!(order_id = %id, "Binance doesn't know an order it took");
                return;
            }
            // Not placed, or not yet: if it is, the stream says so.
            Ok(None) => return,
            Err(e) => {
                tracing::error!(order_id = %id, error = %e, "lookup failed: what the stream missed stays missed");
                return;
            }
        };
        let instrument = order.listed.instrument;
        // Maybe acked already: the OMS lets an ack of an order it has working go by.
        if state.status != "REJECTED" {
            out.events.push_back((now, ExecEvent::Ack(id)));
        }
        trades.sort_by_key(|t| t.id);
        for trade in trades {
            self.on_trade(trade, false, out);
        }
        let end = match state.status.as_str() {
            "FILLED" => None,
            "EXPIRED" | "EXPIRED_IN_MATCH" | "CANCELED" => Some(ExecEvent::Expired(instrument, id)),
            "REJECTED" => Some(ExecEvent::Reject(
                id,
                RejectReason::Venue("REJECTED".to_string()),
            )),
            // Still working: the stream reports the rest.
            _ => return,
        };
        self.in_flight.remove(&id);
        out.events.extend(end.map(|end| (now, end)));
    }
}

/// Answers the executor's requests, one at a time, until `requests` or `events` closes.
pub async fn serve<T: From<Reply>>(
    client: &RestApi,
    mut requests: UnboundedReceiver<ToVenue>,
    events: &Sender<T>,
) {
    while let Some(request) = requests.recv().await {
        let reply = match request {
            ToVenue::Place { order, listed } => place(client, &order, &listed).await,
            ToVenue::LookUp { listed, id } => {
                Reply::LookedUp(id, look_up(client, &listed, id).await)
            }
        };
        if events.send(reply.into()).is_err() {
            return;
        }
    }
}

async fn place(client: &RestApi, order: &Order<New>, listed: &Listed) -> Reply {
    let id = order.order_id();
    let side = match order.side() {
        Side::Buy => NewOrderSideEnum::Buy,
        Side::Sell => NewOrderSideEnum::Sell,
    };
    let params = order
        .quantity()
        .qty()
        .to_string()
        .parse::<Decimal>()
        .map_err(|e| e.to_string())
        .and_then(|quantity| {
            NewOrderParams::builder(listed.symbol.to_string(), side, NewOrderTypeEnum::Market)
                .quantity(quantity)
                .new_client_order_id(id.to_string())
                .new_order_resp_type(NewOrderNewOrderRespTypeEnum::Ack)
                .build()
                .map_err(|e| e.to_string())
        });
    let params = match params {
        Ok(params) => params,
        Err(e) => return Reply::Refused(id, format!("not sent: {e}")),
    };
    match client.new_order(params).await {
        Ok(_) => Reply::Placed(id),
        Err(e) => match e.downcast_ref::<ConnectorError>() {
            Some(
                refused @ (ConnectorError::BadRequestError { .. }
                | ConnectorError::UnauthorizedError { .. }
                | ConnectorError::ForbiddenError { .. }
                | ConnectorError::NotFoundError { .. }
                | ConnectorError::TooManyRequestsError { .. }
                | ConnectorError::RateLimitBanError { .. }),
            ) => Reply::Refused(id, refusal(refused)),
            _ => Reply::Unknown(id, format!("{e:#}")),
        },
    }
}

/// The SDK's message, with Binance's own answer when it kept it: the message alone drops the
/// error code.
fn refusal(e: &ConnectorError) -> String {
    match e {
        ConnectorError::BadRequestError {
            body: Some(body), ..
        } => format!("{e}: {body}"),
        _ => e.to_string(),
    }
}

async fn look_up(
    client: &RestApi,
    listed: &Listed,
    id: OrderId,
) -> Result<Option<(OrderState, Vec<Trade>)>, String> {
    let mut wait = LOOKUP_RETRY;
    let mut attempt = 1;
    loop {
        match try_look_up(client, listed, id).await {
            Ok(found) => return Ok(found),
            Err(e) if attempt < LOOKUP_ATTEMPTS => {
                tracing::warn!(order_id = %id, error = %e, ?wait, "lookup failed, trying again");
                tokio::time::sleep(wait).await;
                wait *= 2;
                attempt += 1;
            }
            Err(e) => return Err(e.to_string()),
        }
    }
}

async fn try_look_up(
    client: &RestApi,
    listed: &Listed,
    id: OrderId,
) -> Result<Option<(OrderState, Vec<Trade>)>, BoxError> {
    let Some(state) = account::order(client, listed, id).await? else {
        return Ok(None);
    };
    let trades = account::trades(client, listed, id, state.venue_id).await?;
    Ok(Some((state, trades)))
}

fn nanos(at: Timestamp) -> i64 {
    i64::try_from(at.as_nanosecond())
        .expect("a Binance time within the i64-nanosecond range (years 1677..2262)")
}
