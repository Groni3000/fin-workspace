//! The user data feed against a local fake server: when it replaces the connection.

mod common;

use std::sync::mpsc::{self, TryRecvError};
use std::time::Duration;

use binance_example::user_feed::{self, Reason, UserEvent, Watchdog};
use binance_example::user_stream::Update;
use binance_sdk::config::ConfigurationWebsocketApi;
use binance_sdk::spot::SpotWsApi;
use common::{
    A_WHILE, Command, Connection, SESSION_STATUS, SOON, Server, USER_DATA_SUBSCRIBE,
    unreachable_url,
};
use tokio::sync::oneshot;
use tokio::task::JoinHandle;
use tokio::time::{Instant, sleep, timeout};

const QUICK: Watchdog = Watchdog {
    check_every: Duration::from_millis(300),
    backoff_min: Duration::from_millis(50),
    backoff_max: Duration::from_millis(200),
    give_up: Duration::from_secs(60),
    down_after: Duration::from_secs(60),
};

const fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

const RESET: &str = "WebSocket protocol error: Connection reset without closing handshake";

/// The demo buy's fill, from `fixtures/demo-user_stream-round_trip.jsonl`.
fn recorded_fill() -> String {
    include_str!("fixtures/demo-user_stream-round_trip.jsonl")
        .lines()
        .nth(1)
        .unwrap()
        .to_string()
}

struct Feed {
    events: mpsc::Receiver<UserEvent>,
    stop: oneshot::Sender<()>,
    task: JoinHandle<()>,
}

impl Feed {
    fn start(url: String, watchdog: Watchdog) -> Self {
        let config = ConfigurationWebsocketApi::builder()
            .api_key("key".to_string())
            .api_secret("secret".to_string())
            .ws_url(url)
            .reconnect_delay(100)
            .build()
            .unwrap();
        let api = SpotWsApi::from_config(config);
        let (events_tx, events) = mpsc::channel();
        let (stop, stopped) = oneshot::channel::<()>();
        let task = tokio::spawn(async move {
            let stopped = async {
                let _ = stopped.await;
            };
            user_feed::run(&api, watchdog, &events_tx, stopped).await;
        });
        Self { events, stop, task }
    }

    async fn next_event(&mut self) -> UserEvent {
        let deadline = Instant::now() + SOON;
        loop {
            match self.events.try_recv() {
                Ok(event) => return event,
                Err(TryRecvError::Empty) if Instant::now() < deadline => sleep(ms(5)).await,
                Err(e) => panic!("no event in time: {e:?}"),
            }
        }
    }

    async fn next_reconnect(&mut self) -> (Reason, Duration) {
        match self.next_event().await {
            UserEvent::Reconnecting { reason, after } => (reason, after),
            other => panic!("expected a reconnect, got {other:?}"),
        }
    }

    async fn assert_subscribed(&mut self) {
        let event = self.next_event().await;
        assert!(matches!(event, UserEvent::Subscribed), "{event:?}");
    }

    async fn assert_no_event(&mut self) {
        sleep(A_WHILE).await;
        let next = self.events.try_recv();
        assert!(next.is_err(), "unexpected event {next:?}");
    }

    async fn stop(self) {
        self.stop.send(()).unwrap();
        timeout(SOON, self.task)
            .await
            .expect("stopped in time")
            .unwrap();
    }
}

fn method(request: &str) -> String {
    let request: serde_json::Value = serde_json::from_str(request).unwrap();
    request["method"].as_str().unwrap().to_string()
}

/// The next connection, once the feed has subscribed and checked on it.
async fn subscribed(server: &mut Server, feed: &mut Feed) -> Connection {
    let mut connection = server.next_connection().await;
    assert_eq!(
        method(&connection.next_received().await),
        USER_DATA_SUBSCRIBE
    );
    assert_eq!(method(&connection.next_received().await), SESSION_STATUS);
    feed.assert_subscribed().await;
    connection
}

/// The replies to the feed's own requests are left out.
#[tokio::test(flavor = "current_thread")]
async fn updates_are_passed_on_and_the_rest_left_out() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;

    let balances = r#"{"subscriptionId":0,"event":{"e":"outboundAccountPosition","E":1795711130230,"u":1795711130230,"B":[]}}"#;
    first.send(Command::Send(balances.to_string()));
    first.send(Command::Send(recorded_fill()));
    first.send(Command::Send("not json".to_string()));
    let event = feed.next_event().await;
    assert!(
        matches!(event, UserEvent::Update(Update::Balances(_))),
        "{event:?}"
    );
    let event = feed.next_event().await;
    assert!(
        matches!(event, UserEvent::Update(Update::Fill { .. })),
        "{event:?}"
    );
    let event = feed.next_event().await;
    assert!(
        matches!(&event, UserEvent::Invalid { raw, .. } if raw == "not json"),
        "{event:?}"
    );
    feed.assert_no_event().await;
    feed.stop().await;
}

/// A subscription that is still there is checked on and kept.
#[tokio::test(flavor = "current_thread")]
async fn a_live_subscription_is_checked_and_kept() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let mut first = subscribed(&mut server, &mut feed).await;

    for _ in 0..3 {
        assert_eq!(method(&first.next_received().await), SESSION_STATUS);
    }
    server.assert_no_connection().await;
    feed.assert_no_event().await;
    feed.stop().await;
}

/// Refused as demo refuses a key it doesn't know: an error reply, then a close.
#[tokio::test(flavor = "current_thread")]
async fn a_refused_subscription_gets_a_fresh_connection() {
    let mut server = Server::start().await;
    server.refuse_subscriptions(1);
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let mut first = server.next_connection().await;
    assert_eq!(method(&first.next_received().await), USER_DATA_SUBSCRIBE);
    assert_eq!(
        feed.next_reconnect().await,
        (
            Reason::SubscribeFailed(
                "Server\u{2010}side response error (code -2015): Invalid API-key, IP, or permissions for action."
                    .to_string()
            ),
            ms(50)
        )
    );
    first.assert_closed().await;
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

/// The SDK would reconnect unsubscribed; the feed connects anew and subscribes.
#[tokio::test(flavor = "current_thread")]
async fn a_dropped_connection_gets_a_fresh_subscription() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;

    first.send(Command::Drop);
    assert_eq!(
        feed.next_reconnect().await,
        (Reason::Dropped(RESET.to_string()), ms(50))
    );
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

/// The SDK would stay on the old connection and later reconnect without a word.
#[tokio::test(flavor = "current_thread")]
async fn a_server_shutdown_gets_a_fresh_subscription() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let mut first = subscribed(&mut server, &mut feed).await;

    first.send(Command::Send(
        r#"{"event":{"e":"serverShutdown"}}"#.to_string(),
    ));
    assert_eq!(
        feed.next_reconnect().await,
        (Reason::ServerShutdown, ms(50))
    );
    first.assert_closed().await;
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

#[tokio::test(flavor = "current_thread")]
async fn an_ended_subscription_gets_a_fresh_one() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;

    let terminated =
        r#"{"subscriptionId":0,"event":{"e":"eventStreamTerminated","E":1796046456631}}"#;
    first.send(Command::Send(terminated.to_string()));
    assert_eq!(feed.next_reconnect().await, (Reason::Terminated, ms(50)));
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

/// The connection stays up and quiet, but the subscription is gone: only the check can tell.
#[tokio::test(flavor = "current_thread")]
async fn a_silently_lost_subscription_is_found_by_the_check() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;

    first.send(Command::Forget);
    assert_eq!(feed.next_reconnect().await, (Reason::NotSubscribed, ms(50)));
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

#[tokio::test(flavor = "current_thread")]
async fn an_unanswered_check_gets_a_fresh_connection() {
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;

    first.send(Command::IgnoreStatus);
    assert_eq!(
        feed.next_reconnect().await,
        (
            Reason::CheckFailed("no answer in 300ms".to_string()),
            ms(50)
        )
    );
    subscribed(&mut server, &mut feed).await;
    feed.stop().await;
}

#[tokio::test(flavor = "current_thread")]
async fn the_wait_doubles_up_to_the_cap_and_resets_after_a_subscription() {
    let mut feed = Feed::start(unreachable_url().await, QUICK);
    let mut waits = Vec::new();
    for _ in 0..4 {
        let (reason, after) = feed.next_reconnect().await;
        assert!(matches!(reason, Reason::ConnectFailed(_)), "{reason:?}");
        waits.push(after);
    }
    assert_eq!(waits, [ms(50), ms(100), ms(200), ms(200)]);
    feed.stop().await;

    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), QUICK);
    let first = subscribed(&mut server, &mut feed).await;
    first.send(Command::Drop);
    assert_eq!(feed.next_reconnect().await.1, ms(50));
    let second = subscribed(&mut server, &mut feed).await;
    second.send(Command::Drop);
    assert_eq!(feed.next_reconnect().await.1, ms(50));
    feed.stop().await;
}

#[tokio::test(flavor = "current_thread")]
async fn no_subscription_for_too_long_ends_the_feed() {
    let watchdog = Watchdog {
        give_up: ms(400),
        ..QUICK
    };
    let mut feed = Feed::start(unreachable_url().await, watchdog);
    let ended = async {
        loop {
            match feed.next_event().await {
                UserEvent::Reconnecting { reason, .. } => {
                    assert!(matches!(reason, Reason::ConnectFailed(_)), "{reason:?}")
                }
                UserEvent::Lost { blind, reason } => {
                    assert!(matches!(reason, Reason::ConnectFailed(_)), "{reason:?}");
                    break blind;
                }
                other => panic!("expected a reconnect or the end, got {other:?}"),
            }
        }
    };
    let blind = timeout(SOON, ended).await.expect("the end in time");
    assert!(blind >= ms(400), "{blind:?}");
    timeout(SOON, feed.task)
        .await
        .expect("ended in time")
        .unwrap();
    assert!(feed.events.try_recv().is_err(), "events after the end");
}

/// Blind time counts from the last time the subscription was known to be there.
#[tokio::test(flavor = "current_thread")]
async fn a_passed_check_restarts_the_blind_time() {
    let watchdog = Watchdog {
        give_up: ms(500),
        ..QUICK
    };
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), watchdog);
    let mut first = subscribed(&mut server, &mut feed).await;
    // Two passed checks: 600 ms subscribed, longer than give_up.
    for _ in 0..2 {
        assert_eq!(method(&first.next_received().await), SESSION_STATUS);
    }
    first.send(Command::Drop);
    assert_eq!(
        feed.next_reconnect().await,
        (Reason::Dropped(RESET.to_string()), ms(50))
    );
    feed.stop().await;
}

/// Not subscribed for `down_after`: `Down` once, however many attempts fail after it; `Back`
/// just before the next `Subscribed`.
#[tokio::test(flavor = "current_thread")]
async fn down_once_then_back_with_the_next_subscription() {
    let watchdog = Watchdog {
        down_after: ms(500),
        ..QUICK
    };
    let mut server = Server::start().await;
    let mut feed = Feed::start(server.url.clone(), watchdog);
    let first = subscribed(&mut server, &mut feed).await;
    // Refused for about 1.2 s: waits of 50, 100, 200 ms and then 200 ms each.
    server.refuse_subscriptions(7);
    first.send(Command::Drop);

    let mut seen = Vec::new();
    loop {
        match feed.next_event().await {
            UserEvent::Reconnecting { .. } => seen.push("reconnecting".to_string()),
            UserEvent::Down { blind } => {
                assert!(blind >= ms(500) && blind < ms(1000), "{blind:?}");
                seen.push("down".to_string());
            }
            UserEvent::Back { after } => {
                assert!(after >= ms(1000), "{after:?}");
                seen.push("back".to_string());
            }
            UserEvent::Subscribed => break,
            other => panic!("unexpected {other:?}"),
        }
    }
    assert_eq!(seen.iter().filter(|e| *e == "down").count(), 1, "{seen:?}");
    assert_eq!(seen.last().map(String::as_str), Some("back"), "{seen:?}");
    let down = seen.iter().position(|e| e == "down").unwrap();
    assert!(down >= 3 && down < seen.len() - 2, "{seen:?}");
    feed.stop().await;
}
