//! Error lines to Telegram, against a fake Bot API.

mod common;

use std::time::Duration;

use binance_example::notify::{self, Flush, Telegram};
use common::rest::{Answer, HttpRequest, Rest};
use tracing_subscriber::layer::SubscriberExt;

const TOKEN: &str = "123456:SECRET";
const SEND: &str = "/bot123456:SECRET/sendMessage";
const OK: &str = r#"{"ok":true,"result":{"message_id":1}}"#;

/// The fake Bot API, on a runtime of its own: the blocking client can't live in one.
struct Bot {
    runtime: tokio::runtime::Runtime,
    rest: Rest,
}

impl Bot {
    fn next(&mut self) -> HttpRequest {
        self.runtime.block_on(self.rest.next("POST", SEND))
    }

    /// Every message sent so far, once the notifier has nothing waiting.
    fn all(&mut self) -> Vec<HttpRequest> {
        let rest = &mut self.rest;
        self.runtime.block_on(async {
            let mut all = Vec::new();
            let next = Duration::from_millis(200);
            while let Ok(request) = tokio::time::timeout(next, rest.next("POST", SEND)).await {
                all.push(request);
            }
            all
        })
    }
}

fn bot(answer: impl Fn(&HttpRequest) -> Answer + Send + Sync + 'static) -> (Bot, Telegram) {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let rest = runtime.block_on(Rest::start(answer));
    let telegram = Telegram::at(&rest.url, TOKEN, -100).unwrap();
    (Bot { runtime, rest }, telegram)
}

/// Logs with `log` through a notifier for `telegram`, then waits for the lines to go out.
fn logged(telegram: Telegram, log: impl FnOnce()) -> Flush {
    let (notifier, flush) = notify::start("cycle-demo".to_string(), telegram);
    let subscriber = tracing_subscriber::registry().with(notifier);
    tracing::subscriber::with_default(subscriber, log);
    flush
}

/// Logs from a module of its own, as the RMS does.
mod rms {
    pub fn refuse() {
        tracing::error!("orders refused: no price seen yet");
    }
}

fn text(request: &HttpRequest) -> String {
    let body: serde_json::Value = serde_json::from_str(&request.body).unwrap();
    assert_eq!(body["chat_id"], -100);
    body["text"].as_str().unwrap().to_string()
}

#[test]
fn error_lines_and_lines_for_the_notifications_go_out_and_nothing_else_does() {
    let (mut bot, telegram) = bot(|_| Answer::Json(200, OK.to_string()));
    let flush = logged(telegram, || {
        tracing::warn!("not this");
        tracing::error!(
            order_id = 7,
            error = "disk full",
            "the journal can't be written"
        );
        tracing::info!("nor this");
        rms::refuse();
        tracing::info!(target: notify::NOTIFY_TARGET, "market data back after 41s");
    });
    assert!(flush.wait(Duration::from_secs(5)));
    // One message or two, as the sending thread happens to wake.
    let lines: Vec<String> = bot
        .all()
        .iter()
        .flat_map(|request| {
            let text = text(request);
            let (name, lines) = text.split_once('\n').unwrap();
            assert_eq!(name, "cycle-demo");
            lines.lines().map(str::to_string).collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(
        lines,
        [
            "[notify] the journal can't be written (order_id=7, error=disk full)",
            "[rms] orders refused: no price seen yet",
            "[notify] market data back after 41s",
        ]
    );
}

#[test]
fn lines_that_come_while_one_goes_out_go_together_a_second_later() {
    let (mut bot, telegram) = bot(|_| Answer::Json(200, OK.to_string()));
    let (notifier, flush) = notify::start("cycle-demo".to_string(), telegram);
    let _logging = tracing::subscriber::set_default(tracing_subscriber::registry().with(notifier));

    tracing::error!("first");
    let first = bot.next();
    let sent = std::time::Instant::now();
    tracing::error!("second");
    tracing::error!("third");
    let then = bot.next();
    assert!(
        sent.elapsed() >= Duration::from_millis(900),
        "{:?}",
        sent.elapsed()
    );
    assert_eq!(text(&first), "cycle-demo\n[notify] first");
    assert_eq!(text(&then), "cycle-demo\n[notify] second\n[notify] third");
    assert!(flush.wait(Duration::from_secs(5)));
}

#[test]
fn a_flood_is_cut_to_what_fits_and_the_rest_counted() {
    let (mut bot, telegram) = bot(|_| Answer::Json(200, OK.to_string()));
    let flush = logged(telegram, || {
        for i in 0..3000 {
            tracing::error!("line {i:04}");
        }
    });
    assert!(flush.wait(Duration::from_secs(10)));
    // Every line is either shown or counted, and no message is longer than Telegram takes.
    let (mut shown, mut counted) = (0, 0);
    for request in bot.all() {
        let text = text(&request);
        assert!(text.chars().count() <= 4096, "{}", text.chars().count());
        let mut lines = text.lines();
        assert_eq!(lines.next(), Some("cycle-demo"));
        for line in lines {
            match line.strip_prefix("… and ") {
                Some(more) => {
                    counted += more
                        .strip_suffix(" more")
                        .unwrap()
                        .parse::<usize>()
                        .unwrap()
                }
                None => shown += 1,
            }
        }
    }
    assert_eq!(shown + counted, 3000);
    assert!(counted > 0);
}

#[test]
fn a_refused_message_is_an_error_without_the_token() {
    let unauthorized = r#"{"ok":false,"error_code":401,"description":"Unauthorized"}"#;
    let (_bot, telegram) = bot(move |_| Answer::Json(401, unauthorized.to_string()));
    let err = telegram.send("hello").unwrap_err();
    assert_eq!(
        err.to_string(),
        format!("Telegram answered 401 Unauthorized: {unauthorized}")
    );
}

#[test]
fn an_unreachable_bot_api_is_an_error_without_the_token() {
    // Nothing listens on port 1.
    let telegram = Telegram::at("http://127.0.0.1:1", TOKEN, -100).unwrap();
    let err = telegram.send("hello").unwrap_err();
    assert!(!format!("{err} {err:?}").contains("SECRET"), "{err:?}");
    assert!(!format!("{telegram:?}").contains("SECRET"));
}
