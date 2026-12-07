//! Our market orders on Binance: placed over REST, followed on the user data stream.
//!
//! [`Executor`] keeps the orders in flight and turns what Binance says about them into
//! [`ExecEvent`]s; it does no I/O. [`serve`] is Binance's side, on the bridge thread: it places
//! orders and looks them up.
//!
//! - An order goes out with `newOrderRespType=ACK`: the answer only says whether Binance took
//!   it. Its ack, fills and expiry come from the stream.
//! - Binance refusing the request (a 4xx answer) is a reject. An answer that doesn't say (none,
//!   or a 5xx) leaves the order in flight, and [`serve`] looks it up once it can no longer reach
//!   Binance's matching engine (its `recvWindow`, 5 s, has passed), and again for a while. Not
//!   found, and not on the stream, it is rejected and given up. A trade of an order given up
//!   panics: Binance traded what the OMS was told never existed.
//! - While the stream is down, orders are rejected: nothing would follow them.
//! - The stream doesn't resend what it missed. After each subscription but the first, every
//!   order in flight is looked up over REST and what is missing goes out. A trade is reported
//!   once, by its id, whichever way it came.

use std::collections::VecDeque;
use std::sync::mpsc::Sender;
use std::time::Duration;

use binance_sdk::errors::ConnectorError;
use binance_sdk::models::{Interval, RateLimitType, RestApiRateLimit};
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
use crate::journal::Journal;
use crate::notify::NOTIFY_TARGET;
use crate::orders::BoxError;
use crate::user_feed::UserEvent;
use crate::user_stream::{Trade, Update};

/// How many times a lookup is tried, and the wait after the first failure (it doubles).
const LOOKUP_ATTEMPTS: u32 = 3;
const LOOKUP_RETRY: Duration = Duration::from_secs(1);
/// When an order whose placing got no answer is looked up, after the answer. Binance forwards
/// a request to its matching engine only within `recvWindow` (5 s) of its timestamp; the later
/// lookups leave room for delays inside the engine, which that doesn't cover.
pub const RESOLVE_AT: [Duration; 4] = [
    Duration::from_secs(6),
    Duration::from_secs(12),
    Duration::from_secs(20),
    Duration::from_secs(30),
];

/// What the executor asks Binance.
#[derive(Debug)]
pub enum ToVenue {
    /// A market order, with its [`OrderId`] as the client id.
    Place { order: Order<New>, listed: Listed },
    /// Where the order stands and its trades: the stream may have missed some of it.
    LookUp { listed: Listed, id: OrderId },
    /// Whether an order whose placing got no answer was placed: looked up on [`serve`]'s
    /// schedule until found.
    Resolve { listed: Listed, id: OrderId },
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
    /// [`ToVenue::Resolve`] didn't find the order by the last lookup, this long after the
    /// answer: what each lookup said.
    NotFound(OrderId, Duration, Vec<String>),
}

/// What the executor has for the queue: events with their own time (ns), which the queue
/// clamps to its clock, and requests for Binance.
#[derive(Debug, Default)]
pub struct Out {
    pub events: VecDeque<(i64, ExecEvent)>,
    pub requests: Vec<ToVenue>,
    /// Lookups that failed: what Binance said, or didn't.
    pub failed_lookups: Vec<String>,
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
    /// What was sent and what Binance said, for a panic.
    history: Vec<String>,
}

/// An order rejected because Binance didn't know it: if it trades after all, we panic.
#[derive(Debug)]
struct GivenUp {
    listed: Listed,
    history: Vec<String>,
}

/// Our orders on Binance, from the request to their end.
#[derive(Debug, Default)]
pub struct Executor {
    /// Subscribed, and nothing since says otherwise.
    up: bool,
    /// How many times the stream has subscribed.
    subscriptions: u64,
    in_flight: HashMap<OrderId, InFlight>,
    given_up: HashMap<OrderId, GivenUp>,
    seen_trades: HashSet<i64>,
    journal: Option<Journal>,
}

impl Executor {
    pub fn new() -> Self {
        Self {
            up: false,
            subscriptions: 0,
            in_flight: HashMap::new(),
            given_up: HashMap::new(),
            seen_trades: HashSet::new(),
            journal: None,
        }
    }

    /// Keeps `journal`: an order goes out only once it's on record.
    pub fn with_journal(journal: Journal) -> Self {
        Self {
            journal: Some(journal),
            ..Self::new()
        }
    }

    /// Orders sent and not yet over.
    pub fn in_flight(&self) -> usize {
        self.in_flight.len()
    }

    /// Looks up every order in flight, and those given up: what the stream missed may be a
    /// trade of one of them.
    pub fn look_up_in_flight(&self, out: &mut Out) {
        for (&id, order) in &self.in_flight {
            let listed = order.listed;
            out.requests.push(ToVenue::LookUp { listed, id });
        }
        for (&id, order) in &self.given_up {
            let listed = order.listed;
            out.requests.push(ToVenue::LookUp { listed, id });
        }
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
            Request::StartTimer(..) => unreachable!("the queue keeps timers"),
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
        if let Some(journal) = &mut self.journal
            && let Err(e) =
                journal.sending(id, &listed, order.side(), order.quantity().qty(), time(now))
        {
            tracing::error!(order_id = %id, error = %e, "the journal can't be written: the order isn't sent");
            let reason = format!("not sent, the journal can't be written: {e}");
            out.events.push_back(reject(RejectReason::Venue(reason)));
            return;
        }
        let sent = format!(
            "sent at {}: market {:?} {} {}",
            time(now),
            order.side(),
            order.quantity().qty(),
            listed.symbol
        );
        self.in_flight.insert(
            id,
            InFlight {
                listed,
                placement: Placement::Sending,
                sent_during: self.subscriptions,
                history: vec![sent],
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
                if self.subscriptions == 1 {
                    tracing::info!("user data stream subscribed, orders go out");
                } else {
                    tracing::info!(
                        in_flight = self.in_flight.len(),
                        "subscribed again, looking up the orders in flight"
                    );
                    self.look_up_in_flight(out);
                }
            }
            UserEvent::Reconnecting { reason, after } => {
                self.up = false;
                tracing::warn!(%reason, ?after, "user data stream reconnecting, orders refused meanwhile");
            }
            UserEvent::Down { blind } => {
                tracing::error!(
                    "user data stream down: not subscribed for {}s, orders refused meanwhile",
                    blind.as_secs()
                );
            }
            UserEvent::Back { after } => {
                tracing::info!(target: NOTIFY_TARGET, "user data stream back after {}s", after.as_secs());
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
                let Some(order) = self.in_flight.get_mut(&id) else {
                    if self.given_up.contains_key(&id) {
                        // An ack: its trade follows and panics. An end: we rejected it already.
                        tracing::error!(order_id = %id, ?event, "Binance reports an order given up");
                    } else {
                        tracing::warn!(order_id = %id, ?event, "an event of an order not in flight");
                    }
                    return;
                };
                if matches!(event, ExecEvent::Ack(_)) {
                    order.placement = Placement::Placed;
                } else {
                    self.end(id);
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
        let Some(order) = self.in_flight.get_mut(&id) else {
            if let Some(given_up) = self.given_up.get(&id) {
                panic!(
                    "Binance traded order {id} after we rejected it as never placed: trade {} of \
                     {} {:?} @ {}; {}",
                    trade.id,
                    trade.fill.quantity().qty(),
                    trade.fill.side(),
                    trade.fill.price(),
                    given_up.history.join("; ")
                );
            }
            tracing::warn!(order_id = %id, trade = trade.id, "a trade of an order not in flight");
            return;
        };
        order.placement = Placement::Placed;
        if let Some(journal) = &mut self.journal
            && let Err(e) = journal.traded(&trade)
        {
            tracing::error!(order_id = %id, trade = trade.id, error = %e, "the journal can't be written: behind until the next write");
        }
        if order_filled {
            self.end(id);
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
                if self.end(id).is_some() {
                    let event = ExecEvent::Reject(id, RejectReason::Venue(why));
                    out.events.push_back((now, event));
                }
            }
            Reply::Unknown(id, why) => {
                tracing::error!(order_id = %id, %why, "placed or not: looking it up");
                if let Some(order) = self.in_flight.get_mut(&id) {
                    order.history.push(format!("no answer: {why}"));
                    order.placement = Placement::Unknown;
                    let listed = order.listed;
                    out.requests.push(ToVenue::Resolve { listed, id });
                }
            }
            Reply::LookedUp(id, found) => self.looked_up(now, id, found, out),
            Reply::NotFound(id, after, lookups) => self.not_found(now, id, after, lookups, out),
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

    /// Rejects and gives up an order Binance didn't know `after` its answer, unless the stream
    /// has reported it meanwhile.
    fn not_found(
        &mut self,
        now: i64,
        id: OrderId,
        after: Duration,
        lookups: Vec<String>,
        out: &mut Out,
    ) {
        let Some(order) = self.in_flight.get(&id) else {
            return;
        };
        if order.placement == Placement::Placed {
            tracing::error!(order_id = %id, ?lookups, "lookups didn't find an order the stream reported");
            return;
        }
        let order = self.end(id).expect("in flight");
        let mut history = order.history;
        history.extend(lookups);
        let reason =
            format!("no answer when placed, and Binance didn't know the order {after:?} later");
        tracing::error!(order_id = %id, history = ?history, "rejected as never placed: {reason}");
        let listed = order.listed;
        self.given_up.insert(id, GivenUp { listed, history });
        let event = ExecEvent::Reject(id, RejectReason::Venue(reason));
        out.events.push_back((now, event));
    }

    fn looked_up(
        &mut self,
        now: i64,
        id: OrderId,
        found: Result<Option<(OrderState, Vec<Trade>)>, String>,
        out: &mut Out,
    ) {
        let Some(order) = self.in_flight.get_mut(&id) else {
            if !self.given_up.contains_key(&id) {
                tracing::debug!(order_id = %id, "looked up after the stream ended it: nothing new");
                return;
            }
            if let Ok(Some((_, trades))) = found {
                // Each panics: Binance traded an order given up.
                for trade in trades {
                    self.on_trade(trade, false, out);
                }
            }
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
                out.failed_lookups
                    .push(format!("lookup of {id} failed: {e}"));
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
        self.end(id);
        out.events.extend(end.map(|end| (now, end)));
    }

    /// Order `id` is over: out of flight, and off the journal's record.
    fn end(&mut self, id: OrderId) -> Option<InFlight> {
        let order = self.in_flight.remove(&id)?;
        if let Some(journal) = &mut self.journal
            && let Err(e) = journal.ended(id)
        {
            tracing::error!(order_id = %id, error = %e, "the journal can't be written: behind until the next write");
        }
        Some(order)
    }
}

/// Answers the executor's requests until `requests` closes, each as a task of its own: a
/// lookup that waits doesn't hold up an order. An order whose placing got no answer is looked
/// up `resolve_at` after the answer ([`RESOLVE_AT`] live).
pub async fn serve<T: From<Reply> + Send + 'static>(
    client: &RestApi,
    mut requests: UnboundedReceiver<ToVenue>,
    events: &Sender<T>,
    resolve_at: &[Duration],
) {
    while let Some(request) = requests.recv().await {
        let (client, events) = (client.clone(), events.clone());
        let resolve_at = resolve_at.to_vec();
        tokio::spawn(async move {
            let reply = match request {
                ToVenue::Place { order, listed } => place(&client, &order, &listed).await,
                ToVenue::LookUp { listed, id } => {
                    Reply::LookedUp(id, look_up(&client, &listed, id).await)
                }
                ToVenue::Resolve { listed, id } => resolve(&client, &listed, id, &resolve_at).await,
            };
            // Closed: the queue is gone, and nobody is left to tell.
            let _ = events.send(reply.into());
        });
    }
}

/// Looks up `at` each time after now until Binance knows the order.
async fn resolve(client: &RestApi, listed: &Listed, id: OrderId, at: &[Duration]) -> Reply {
    let start = tokio::time::Instant::now();
    let mut lookups = Vec::new();
    for &at in at {
        tokio::time::sleep_until(start + at).await;
        match try_look_up(client, listed, id).await {
            Ok(Some(found)) => return Reply::LookedUp(id, Ok(Some(found))),
            Ok(None) => lookups.push(format!("{at:?} later: not found")),
            Err(e) => lookups.push(format!(
                "{at:?} later: lookup failed: {}",
                without_url(&e.to_string())
            )),
        }
    }
    Reply::NotFound(id, at.last().copied().unwrap_or_default(), lookups)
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
        Ok(response) => {
            for warning in near_limits(response.rate_limits.as_deref().unwrap_or_default()) {
                tracing::warn!("{warning}");
            }
            Reply::Placed(id)
        }
        Err(e) => match e.downcast_ref::<ConnectorError>() {
            Some(
                refused @ (ConnectorError::BadRequestError { .. }
                | ConnectorError::UnauthorizedError { .. }
                | ConnectorError::ForbiddenError { .. }
                | ConnectorError::NotFoundError { .. }
                | ConnectorError::TooManyRequestsError { .. }
                | ConnectorError::RateLimitBanError { .. }),
            ) => Reply::Refused(id, refusal(refused)),
            _ => Reply::Unknown(id, without_url(&format!("{e:#}"))),
        },
    }
}

/// Binance's limits as `exchangeInfo` lists them, the same on live and demo: what, per how many
/// of what, how much, and in words.
const LIMITS: [(RateLimitType, u32, Interval, u32, &str); 3] = [
    (
        RateLimitType::RequestWeight,
        1,
        Interval::Minute,
        6000,
        "request weight per minute",
    ),
    (
        RateLimitType::Orders,
        10,
        Interval::Second,
        100,
        "orders per 10 s",
    ),
    (
        RateLimitType::Orders,
        1,
        Interval::Day,
        200_000,
        "orders per day",
    ),
];

/// A warning for each limit `used` has reached 80% of, from what Binance says with an answer.
pub fn near_limits(used: &[RestApiRateLimit]) -> Vec<String> {
    used.iter()
        .filter_map(|used| {
            let (_, _, _, limit, words) = LIMITS.iter().find(|(what, per, interval, _, _)| {
                *what == used.rate_limit_type
                    && *per == used.interval_num
                    && *interval == used.interval
            })?;
            (used.count * 5 >= limit * 4)
                .then(|| format!("rate limit: {} of {limit} {words} used", used.count))
        })
        .collect()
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

pub(crate) async fn look_up(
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
            Err(e) => return Err(without_url(&e.to_string())),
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

/// An SDK error's text without the request's URL: the SDK names it on a network error, with the
/// whole signed query.
fn without_url(error: &str) -> String {
    let Some(start) = error.find("(https://") else {
        return error.to_string();
    };
    match error[start..].find(')') {
        Some(end) => format!("{}(…){}", &error[..start], &error[start + end + 1..]),
        None => format!("{}(…)", &error[..start]),
    }
}

/// A queue time (ns), as a time.
fn time(ns: i64) -> Timestamp {
    Timestamp::from_nanosecond(i128::from(ns)).unwrap_or(Timestamp::UNIX_EPOCH)
}

fn nanos(at: Timestamp) -> i64 {
    i64::try_from(at.as_nanosecond())
        .expect("a Binance time within the i64-nanosecond range (years 1677..2262)")
}

#[cfg(test)]
mod tests {
    use super::without_url;

    /// The shape of the demo order's error when our client timed out (its query cut short here).
    #[test]
    fn the_url_is_cut_from_an_error() {
        let error = "Connector client error: HTTP request failed: error sending request for url \
                     (https://demo-api.binance.com/api/v3/order?newClientOrderId=01a22f58-c115-77b5\
                     -8605-a9e1b6adf435&timestamp=1796090676001&type=MARKET&signature=abc): \
                     operation timed out";
        assert_eq!(
            without_url(error),
            "Connector client error: HTTP request failed: error sending request for url (…): \
             operation timed out"
        );
        assert_eq!(without_url("Bad request: -2013"), "Bad request: -2013");
    }
}
