//! The account's own events from a user data subscription that stays alive.
//!
//! The SDK's WebSocket API reconnects by itself but never subscribes again, and after a
//! `serverShutdown` it reconnects without an `Open`. So [`run`] owns the connection: on any sign
//! of trouble it drops it, connects anew and subscribes again. A subscription can also go without
//! a sign (the SDK swaps its connection every 23 hours), so `session.status` is asked every
//! [`Watchdog::check_every`] whether it is still there.
//!
//! Nothing missed in between is sent again: after each [`UserEvent::Subscribed`] but the first,
//! whatever happened to the orders in flight has to be asked for.

use std::fmt::{self, Display};
use std::future::Future;
use std::pin::pin;
use std::sync::mpsc::Sender;
use std::time::Duration;

use binance_sdk::models::WebsocketEvent;
use binance_sdk::spot::websocket_api::{
    SessionStatusParams, UserDataStreamSubscribeSignatureParams, WebsocketApi, WebsocketApiHandle,
};
use tokio::sync::mpsc::{UnboundedReceiver, unbounded_channel};
use tokio::time::{Instant, MissedTickBehavior, interval_at, sleep, timeout};

use crate::user_stream::{self, ParseError, Update};

/// How often to check the subscription, how long to wait between attempts, and when to stop.
#[derive(Debug, Clone, Copy)]
pub struct Watchdog {
    /// How often `session.status` is asked whether the subscription is still there. Also how
    /// long the subscription and each check may take.
    pub check_every: Duration,
    /// The wait before the first new connection. It doubles with each failure in a row and is
    /// back to this after a subscription.
    pub backoff_min: Duration,
    pub backoff_max: Duration,
    /// Not known to be subscribed for this long: the feed ends with [`UserEvent::Lost`].
    /// Checked as each attempt ends.
    pub give_up: Duration,
    /// Not known to be subscribed for this long: [`UserEvent::Down`], once; [`UserEvent::Back`]
    /// with the next subscription. Checked as each attempt ends.
    pub down_after: Duration,
}

impl Default for Watchdog {
    fn default() -> Self {
        Self {
            check_every: Duration::from_secs(60),
            backoff_min: Duration::from_secs(1),
            backoff_max: Duration::from_secs(60),
            give_up: Duration::from_secs(10 * 60),
            down_after: Duration::from_secs(30),
        }
    }
}

#[derive(Debug)]
pub enum UserEvent {
    /// Subscribed, and `session.status` agrees. After a [`UserEvent::Reconnecting`], whatever
    /// happened in between is missed.
    Subscribed,
    Update(Update),
    /// A message that didn't parse. The feed carries on.
    Invalid {
        raw: String,
        error: ParseError,
    },
    /// The connection is being replaced; the next one is made `after` this long.
    Reconnecting {
        reason: Reason,
        after: Duration,
    },
    /// Not known to be subscribed for [`Watchdog::down_after`]: sent once, before the reconnect.
    Down {
        blind: Duration,
    },
    /// Subscribed again after [`UserEvent::Down`], just before [`UserEvent::Subscribed`]; `after`
    /// this long without.
    Back {
        after: Duration,
    },
    /// Not known to be subscribed for [`Watchdog::give_up`]; the feed has ended. The last
    /// event. `reason`: why the last attempt ended.
    Lost {
        blind: Duration,
        reason: Reason,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason {
    ConnectFailed(String),
    /// The subscription failed or got no answer.
    SubscribeFailed(String),
    /// The SDK reported the connection broken or closed.
    Dropped(String),
    /// Binance ended the subscription (`eventStreamTerminated`).
    Terminated,
    /// Binance will close the connection soon (`serverShutdown`).
    ServerShutdown,
    /// `session.status` says there's no subscription on this connection.
    NotSubscribed,
    /// `session.status` failed or got no answer.
    CheckFailed(String),
}

impl Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Reason::ConnectFailed(e) => write!(f, "cannot connect: {e}"),
            Reason::SubscribeFailed(e) => write!(f, "cannot subscribe: {e}"),
            Reason::Dropped(e) => write!(f, "connection lost: {e}"),
            Reason::Terminated => write!(f, "subscription ended by Binance"),
            Reason::ServerShutdown => write!(f, "Binance is shutting the connection down"),
            Reason::NotSubscribed => write!(f, "the subscription is gone"),
            Reason::CheckFailed(e) => write!(f, "subscription check failed: {e}"),
        }
    }
}

/// Sends the account's events until `stop` completes, `events` is closed, or
/// [`Watchdog::give_up`] passes without a subscription. `api` signs with the account's keys.
/// `events` may carry more than the account's events: anything a [`UserEvent`] turns into.
pub async fn run<T: From<UserEvent>>(
    api: &WebsocketApiHandle,
    watchdog: Watchdog,
    events: &Sender<T>,
    stop: impl Future<Output = ()>,
) {
    let mut stop = pin!(stop);
    let mut backoff = watchdog.backoff_min;
    let mut alive = Instant::now();
    let mut down = false;
    loop {
        let connected = tokio::select! {
            connected = connect(api, watchdog.check_every) => connected,
            () = &mut stop => return,
        };
        let reason = match connected {
            Err(reason) => reason,
            Ok((connection, mut sdk_events)) => {
                if down {
                    down = false;
                    let after = alive.elapsed();
                    if events.send(UserEvent::Back { after }.into()).is_err() {
                        return;
                    }
                }
                alive = Instant::now();
                backoff = watchdog.backoff_min;
                let ended = match events.send(UserEvent::Subscribed.into()) {
                    Err(_) => None,
                    Ok(()) => tokio::select! {
                        ended = watch(&connection, &mut sdk_events, watchdog.check_every, events, &mut alive) => ended,
                        () = &mut stop => None,
                    },
                };
                // Dropped, not disconnected: `disconnect` first waits up to 30 s for pending
                // requests, and a connection given up on may have one, like an unanswered check.
                // Dropping sends the close frame at once.
                drop(connection);
                match ended {
                    Some(reason) => reason,
                    None => return,
                }
            }
        };
        let blind = alive.elapsed();
        if blind >= watchdog.give_up {
            let _ = events.send(UserEvent::Lost { blind, reason }.into());
            return;
        }
        if !down && blind >= watchdog.down_after {
            down = true;
            if events.send(UserEvent::Down { blind }.into()).is_err() {
                return;
            }
        }
        let after = backoff;
        backoff = (backoff * 2).min(watchdog.backoff_max);
        if events
            .send(UserEvent::Reconnecting { reason, after }.into())
            .is_err()
        {
            return;
        }
        tokio::select! {
            () = sleep(after) => {}
            () = &mut stop => return,
        }
    }
}

/// A new connection, subscribed and checked, with the SDK's events on it.
async fn connect(
    api: &WebsocketApiHandle,
    within: Duration,
) -> Result<(WebsocketApi, UnboundedReceiver<WebsocketEvent>), Reason> {
    let connection = api
        .connect()
        .await
        .map_err(|e| Reason::ConnectFailed(format!("{e:#}")))?;
    let (tx, rx) = unbounded_channel();
    // Runs as long as the connection does, whether or not the `Subscription` is kept.
    connection.subscribe_on_ws_events(move |event| {
        let _ = tx.send(event);
    });
    // On failure the connection is dropped, which closes it (see `run`).
    subscribe(&connection, within).await?;
    Ok((connection, rx))
}

async fn subscribe(connection: &WebsocketApi, within: Duration) -> Result<(), Reason> {
    let params = UserDataStreamSubscribeSignatureParams::default();
    timeout(
        within,
        connection.user_data_stream_subscribe_signature(params),
    )
    .await
    .map_err(|_| Reason::SubscribeFailed(format!("no answer in {within:?}")))?
    .map_err(|e| Reason::SubscribeFailed(format!("{e:#}")))?;
    check(connection, within).await
}

/// Asks `session.status` whether this connection is subscribed.
async fn check(connection: &WebsocketApi, within: Duration) -> Result<(), Reason> {
    let answer = timeout(
        within,
        connection.session_status(SessionStatusParams::default()),
    )
    .await
    .map_err(|_| Reason::CheckFailed(format!("no answer in {within:?}")))?
    .map_err(|e| Reason::CheckFailed(format!("{e:#}")))?;
    let status = answer
        .data()
        .map_err(|e| Reason::CheckFailed(format!("{e:#}")))?;
    match status.user_data_stream {
        Some(true) => Ok(()),
        _ => Err(Reason::NotSubscribed),
    }
}

/// Passes updates on until the connection has to be replaced, and says why. `None`: `events`
/// is closed.
async fn watch<T: From<UserEvent>>(
    connection: &WebsocketApi,
    sdk_events: &mut UnboundedReceiver<WebsocketEvent>,
    check_every: Duration,
    events: &Sender<T>,
    alive: &mut Instant,
) -> Option<Reason> {
    let mut checks = interval_at(Instant::now() + check_every, check_every);
    checks.set_missed_tick_behavior(MissedTickBehavior::Delay);
    loop {
        let event = tokio::select! {
            Some(event) = sdk_events.recv() => event,
            _ = checks.tick() => match check(connection, check_every).await {
                Ok(()) => {
                    *alive = Instant::now();
                    continue;
                }
                Err(reason) => return Some(reason),
            },
        };
        let out = match event {
            WebsocketEvent::Message(raw) => {
                match user_stream::parse(&raw, crate::instruments::symbols()) {
                    // The answers to our own requests.
                    Ok(Update::Other) => continue,
                    Ok(Update::Terminated) => return Some(Reason::Terminated),
                    Ok(Update::ServerShutdown) => return Some(Reason::ServerShutdown),
                    Ok(update) => UserEvent::Update(update),
                    Err(error) => UserEvent::Invalid { raw, error },
                }
            }
            WebsocketEvent::Error(e) => return Some(Reason::Dropped(e)),
            WebsocketEvent::Close(code, why) => {
                return Some(Reason::Dropped(format!("closed with {code} {why}")));
            }
            WebsocketEvent::Open | WebsocketEvent::Ping | WebsocketEvent::Pong => continue,
        };
        events.send(out.into()).ok()?;
    }
}
