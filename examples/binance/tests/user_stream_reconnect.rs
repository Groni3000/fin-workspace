//! What the SDK's WebSocket API does with a user data subscription when the server goes away,
//! against a local fake server.

mod common;

use binance_sdk::config::ConfigurationWebsocketApi;
use binance_sdk::models::WebsocketEvent;
use binance_sdk::spot::SpotWsApi;
use binance_sdk::spot::websocket_api::{UserDataStreamSubscribeSignatureParams, WebsocketApi};
use common::{Command, Connection, SOON, Server, USER_DATA_SUBSCRIBE};
use tokio::sync::mpsc::{UnboundedReceiver, unbounded_channel};
use tokio::time::timeout;

const EVENT: &str = r#"{"subscriptionId":0,"event":{"e":"outboundAccountPosition","E":1795711130230,"u":1795711130230,"B":[]}}"#;
const RESET: &str = "WebSocket protocol error: Connection reset without closing handshake";

/// The SDK's events, without pings and pongs.
#[derive(Debug, PartialEq)]
enum Event {
    Open,
    Message(String),
    Error(String),
    Close(u16),
}

struct Client {
    api: WebsocketApi,
    events: UnboundedReceiver<Event>,
}

impl Client {
    /// Connects and subscribes to the user data stream, the way `user_stream` does.
    async fn subscribed(server: &mut Server) -> (Self, Connection) {
        let config = ConfigurationWebsocketApi::builder()
            .api_key("key".to_string())
            .api_secret("secret".to_string())
            .ws_url(server.url.clone())
            .reconnect_delay(100)
            .build()
            .unwrap();
        let api = SpotWsApi::from_config(config).connect().await.unwrap();
        let (events_tx, events) = unbounded_channel();
        api.subscribe_on_ws_events(move |event| {
            let event = match event {
                WebsocketEvent::Open => Event::Open,
                WebsocketEvent::Message(m) => Event::Message(m),
                WebsocketEvent::Error(e) => Event::Error(e),
                WebsocketEvent::Close(code, _) => Event::Close(code),
                WebsocketEvent::Ping | WebsocketEvent::Pong => return,
            };
            let _ = events_tx.send(event);
        });
        let mut first = server.next_connection().await;
        let (reply, _stream) = api
            .user_data_stream_subscribe_signature(UserDataStreamSubscribeSignatureParams::default())
            .await
            .unwrap();
        assert_eq!(reply.data().unwrap().subscription_id, Some(0));
        assert_eq!(method(&first.next_received().await), USER_DATA_SUBSCRIBE);
        let mut client = Self { api, events };
        assert_eq!(client.next_event().await, Event::Open);
        let event = client.next_event().await;
        let Event::Message(reply) = event else {
            panic!("expected the subscribe reply, got {event:?}")
        };
        assert!(reply.contains(r#""subscriptionId":0"#), "{reply}");
        first.send(Command::Send(EVENT.to_string()));
        assert_eq!(client.next_event().await, Event::Message(EVENT.to_string()));
        (client, first)
    }

    async fn next_event(&mut self) -> Event {
        timeout(SOON, self.events.recv())
            .await
            .expect("an event in time")
            .unwrap()
    }
}

fn method(request: &str) -> String {
    let request: serde_json::Value = serde_json::from_str(request).unwrap();
    request["method"].as_str().unwrap().to_string()
}

/// The connection comes back, but without the subscription: the new one stays silent unless
/// someone subscribes again.
#[tokio::test(flavor = "current_thread")]
async fn a_dropped_connection_comes_back_unsubscribed() {
    let mut server = Server::start().await;
    let (mut client, first) = Client::subscribed(&mut server).await;

    first.send(Command::Drop);
    assert_eq!(client.next_event().await, Event::Error(RESET.to_string()));
    let mut second = server.next_connection().await;
    assert_eq!(client.next_event().await, Event::Open);
    second.assert_nothing_received().await;
}

/// Binance's `serverShutdown` means "this connection will go soon". The SDK tries to move to a
/// new one but gets an empty URL ("Renewal in progress <id>→" in its log) and stays on the old
/// one, which keeps working. When the server then drops it, the SDK reconnects, unsubscribed,
/// and this time without an `Open`.
#[tokio::test(flavor = "current_thread")]
async fn after_a_server_shutdown_the_reconnect_is_silent() {
    let mut server = Server::start().await;
    let (mut client, first) = Client::subscribed(&mut server).await;

    let shutdown = r#"{"event":{"e":"serverShutdown"}}"#;
    first.send(Command::Send(shutdown.to_string()));
    assert_eq!(
        client.next_event().await,
        Event::Message(shutdown.to_string())
    );
    server.assert_no_connection().await;
    first.send(Command::Send(EVENT.to_string()));
    assert_eq!(client.next_event().await, Event::Message(EVENT.to_string()));

    first.send(Command::Drop);
    assert_eq!(client.next_event().await, Event::Error(RESET.to_string()));
    let mut second = server.next_connection().await;
    second.assert_nothing_received().await;
    second.send(Command::Send(EVENT.to_string()));
    assert_eq!(client.next_event().await, Event::Message(EVENT.to_string()));
}

/// Subscribing again on the same client after it reconnected brings the events back.
#[tokio::test(flavor = "current_thread")]
async fn subscribing_again_after_the_reconnect_works() {
    let mut server = Server::start().await;
    let (mut client, first) = Client::subscribed(&mut server).await;

    first.send(Command::Drop);
    assert_eq!(client.next_event().await, Event::Error(RESET.to_string()));
    let mut second = server.next_connection().await;
    assert_eq!(client.next_event().await, Event::Open);
    let (reply, _stream) = client
        .api
        .user_data_stream_subscribe_signature(UserDataStreamSubscribeSignatureParams::default())
        .await
        .unwrap();
    assert_eq!(reply.data().unwrap().subscription_id, Some(0));
    assert_eq!(method(&second.next_received().await), USER_DATA_SUBSCRIBE);
    let Event::Message(reply) = client.next_event().await else {
        panic!("expected the subscribe reply")
    };
    assert!(reply.contains(r#""subscriptionId":0"#), "{reply}");
    second.send(Command::Send(EVENT.to_string()));
    assert_eq!(client.next_event().await, Event::Message(EVENT.to_string()));
}
