//! A fake Binance stream server on localhost.

// Each test file uses part of it.
#![allow(dead_code)]

pub mod rest;

/// A directory of its own for a test, empty at the start and gone at the end.
pub struct Temp(std::path::PathBuf);

impl Temp {
    pub fn new(test: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("binance-example-{}-{test}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    /// A file in it.
    pub fn file(&self, name: &str) -> std::path::PathBuf {
        self.0.join(name)
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use engine::liveness::{Defaults, Limits, Liveness};
use futures_util::{SinkExt, StreamExt};
use tokio::net::TcpListener;
use tokio::sync::mpsc::{UnboundedReceiver, UnboundedSender, unbounded_channel};
use tokio::time::timeout;
use tokio_tungstenite::tungstenite::Message;
use tokio_tungstenite::tungstenite::handshake::server::{Request, Response};
use tokio_tungstenite::tungstenite::protocol::CloseFrame;

pub const STREAM: &str = "btcusdt@kline_1s";

pub const CANDLE: &str = r#"{"stream":"btcusdt@kline_1s","data":{"e":"kline","E":1795657567024,"s":"BTCUSDT","k":{"t":1795657565000,"T":1795657565999,"s":"BTCUSDT","i":"1s","f":-1,"L":-1,"o":"60760.01000000","c":"60760.01000000","h":"60760.01000000","l":"60760.01000000","v":"0.00000000","n":0,"x":true,"q":"0.00000000","V":"0.00000000","Q":"0.00000000","B":"0"}}}"#;

/// [`CANDLE`], opening `s` seconds later.
pub fn candle_at(s: i64) -> String {
    let open = 1_795_657_565_000 + s * 1000;
    CANDLE.replace(
        r#""t":1795657565000,"T":1795657565999"#,
        &format!(r#""t":{open},"T":{}"#, open + 999),
    )
}

/// [`candle_at`] with trades: a volume of 0.5.
pub fn trade_at(s: i64) -> String {
    candle_at(s).replace(r#""v":"0.00000000""#, r#""v":"0.50000000""#)
}

/// Every candle current: the recorded candles are days old, and orders go to Binance from the
/// first. Nothing heard for 20 s stops the queue, so a test waiting for what never comes fails
/// instead of hanging.
#[allow(dead_code)]
pub fn always_current() -> Liveness<Defaults> {
    let limits = Limits {
        current_within: Duration::MAX,
        behind_after: Duration::MAX,
        silent_after: Duration::from_secs(10),
        give_up_after: Duration::from_secs(10),
    };
    Liveness::new(Defaults, limits, jiff::Timestamp::now())
}

/// Long enough for anything that happens on localhost.
pub const SOON: Duration = Duration::from_secs(2);

/// How long the SDK may take to connect: longer than [`SOON`], as many tests starting at once
/// on a busy machine have taken over 2 s.
pub const CONNECTING: Duration = Duration::from_secs(10);
/// How long to wait before concluding that something doesn't happen.
pub const A_WHILE: Duration = Duration::from_millis(700);

/// Accepts connections and replies to `SUBSCRIBE` like Binance does.
pub struct Server {
    pub url: String,
    connections: UnboundedReceiver<Connection>,
    /// How many user data subscriptions to refuse, on whichever connections they come.
    refusals: Arc<AtomicUsize>,
}

/// The server's side of one connection.
pub struct Connection {
    /// The requested path with its query.
    pub path: String,
    commands: UnboundedSender<Command>,
    /// Text frames from the client.
    received: UnboundedReceiver<String>,
}

pub enum Command {
    Send(String),
    /// A ping frame, as Binance sends about every 20 s.
    Ping,
    Close(u16),
    /// Closes the TCP connection without a close frame.
    Drop,
    /// Ends the user data subscription silently: `session.status` says so from now on.
    Forget,
    /// Stops answering `session.status`.
    IgnoreStatus,
}

impl Server {
    // The handshake callback's error type is tungstenite's, an HTTP response.
    #[allow(clippy::result_large_err)]
    pub async fn start() -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let url = format!("ws://{}", listener.local_addr().unwrap());
        let (connections_tx, connections) = unbounded_channel();
        let refusals = Arc::new(AtomicUsize::new(0));
        let refusals_left = Arc::clone(&refusals);
        tokio::spawn(async move {
            loop {
                let (tcp, _) = listener.accept().await.unwrap();
                let mut path = String::new();
                let ws =
                    tokio_tungstenite::accept_hdr_async(tcp, |req: &Request, resp: Response| {
                        path = req.uri().to_string();
                        Ok(resp)
                    })
                    .await
                    .unwrap();
                let (commands, mut commands_rx) = unbounded_channel();
                let (received_tx, received) = unbounded_channel();
                let _ = connections_tx.send(Connection {
                    path,
                    commands,
                    received,
                });
                let refusals = Arc::clone(&refusals_left);
                tokio::spawn(async move {
                    let (mut sink, mut stream) = ws.split();
                    let mut answers = Answers {
                        refusals,
                        ..Answers::default()
                    };
                    loop {
                        tokio::select! {
                            command = commands_rx.recv() => match command {
                                Some(Command::Send(text)) => { let _ = sink.send(Message::text(text)).await; }
                                Some(Command::Ping) => { let _ = sink.send(Message::Ping(Vec::new().into())).await; }
                                Some(Command::Close(code)) => {
                                    let frame = CloseFrame { code: code.into(), reason: "".into() };
                                    let _ = sink.send(Message::Close(Some(frame))).await;
                                }
                                Some(Command::Forget) => answers.user_data = false,
                                Some(Command::IgnoreStatus) => answers.ignore_status = true,
                                Some(Command::Drop) | None => return,
                            },
                            message = stream.next() => match message {
                                Some(Ok(Message::Text(text))) => {
                                    let text = text.to_string();
                                    if let Some(reply) = answers.reply(&text) {
                                        let _ = sink.send(Message::text(reply)).await;
                                    }
                                    if answers.refused {
                                        // As demo does after refusing a key.
                                        let frame = CloseFrame { code: 1008.into(), reason: "disconnected".into() };
                                        let _ = sink.send(Message::Close(Some(frame))).await;
                                    }
                                    let _ = received_tx.send(text);
                                }
                                Some(Ok(_)) => {}
                                Some(Err(_)) | None => return,
                            },
                        }
                    }
                });
            }
        });
        Self {
            url,
            connections,
            refusals,
        }
    }

    pub async fn next_connection(&mut self) -> Connection {
        timeout(CONNECTING, self.connections.recv())
            .await
            .expect("a connection in time")
            .unwrap()
    }

    /// Refuses the next `n` user data subscriptions as Binance refuses an unknown key, and
    /// closes their connections.
    pub fn refuse_subscriptions(&self, n: usize) {
        self.refusals.store(n, Ordering::SeqCst);
    }

    pub async fn assert_no_connection(&mut self) {
        assert!(
            timeout(A_WHILE, self.connections.recv()).await.is_err(),
            "unexpected connection"
        );
    }
}

/// What the server answers by itself on one connection, as Binance does.
#[derive(Default)]
struct Answers {
    /// The user data stream is subscribed on this connection.
    user_data: bool,
    ignore_status: bool,
    refusals: Arc<AtomicUsize>,
    /// A subscription was just refused: the connection is closed next.
    refused: bool,
}

impl Answers {
    fn take_refusal(&self) -> bool {
        self.refusals
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
            .is_ok()
    }

    fn reply(&mut self, text: &str) -> Option<String> {
        let request: serde_json::Value = serde_json::from_str(text).ok()?;
        let id = &request["id"];
        match request["method"].as_str()? {
            "SUBSCRIBE" => Some(format!(r#"{{"result":null,"id":{id}}}"#)),
            USER_DATA_SUBSCRIBE if self.take_refusal() => {
                self.refused = true;
                // Recorded on demo with testnet keys, rate limits left out.
                Some(format!(
                    r#"{{"id":{id},"status":401,"error":{{"code":-2015,"msg":"Invalid API-key, IP, or permissions for action."}}}}"#
                ))
            }
            USER_DATA_SUBSCRIBE => {
                self.user_data = true;
                Some(format!(
                    r#"{{"id":{id},"status":200,"result":{{"subscriptionId":0}}}}"#
                ))
            }
            // Recorded on demo, rate limits left out.
            SESSION_STATUS if !self.ignore_status => Some(format!(
                r#"{{"id":{id},"status":200,"result":{{"apiKey":null,"authorizedSince":null,"connectedSince":1796046455564,"returnRateLimits":true,"serverTime":1796046458925,"userDataStream":{}}}}}"#,
                self.user_data
            )),
            _ => None,
        }
    }
}

pub const SESSION_STATUS: &str = "session.status";

/// The WebSocket API method of a signed user data subscription.
pub const USER_DATA_SUBSCRIBE: &str = "userDataStream.subscribe.signature";

impl Connection {
    pub fn send(&self, command: Command) {
        self.commands.send(command).unwrap();
    }

    pub async fn next_received(&mut self) -> String {
        timeout(SOON, self.received.recv())
            .await
            .expect("a frame in time")
            .unwrap()
    }

    pub async fn assert_nothing_received(&mut self) {
        assert!(
            timeout(A_WHILE, self.received.recv()).await.is_err(),
            "unexpected frame"
        );
    }
    /// The client's `SUBSCRIBE` for [`STREAM`].
    pub async fn assert_subscribed(&mut self) {
        let request: serde_json::Value = serde_json::from_str(&self.next_received().await).unwrap();
        assert_eq!(request["method"], "SUBSCRIBE");
        assert_eq!(request["params"], serde_json::json!([STREAM]));
    }

    /// The client has closed the connection.
    pub async fn assert_closed(&mut self) {
        let next = timeout(SOON, self.received.recv())
            .await
            .expect("closed in time");
        assert_eq!(next, None);
    }
}

/// A URL nobody listens on.
pub async fn unreachable_url() -> String {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    format!("ws://{}", listener.local_addr().unwrap())
}
