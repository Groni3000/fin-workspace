//! A panic goes to Telegram. The only test in this file: it sets the process's panic hook and
//! global subscriber.

mod common;

use std::time::Duration;

use binance_example::notify::{self, Telegram};
use common::rest::{Answer, Rest};
use tracing_subscriber::layer::SubscriberExt;

#[test]
fn a_panic_goes_out_before_the_usual_message() {
    let runtime = tokio::runtime::Runtime::new().unwrap();
    let mut rest = runtime.block_on(Rest::start(|_| {
        Answer::Json(200, r#"{"ok":true,"result":{"message_id":1}}"#.to_string())
    }));
    let telegram = Telegram::at(&rest.url, "1:T", -100).unwrap();
    let (notifier, flush) = notify::start("cycle-demo".to_string(), telegram);
    tracing::subscriber::set_global_default(tracing_subscriber::registry().with(notifier)).unwrap();
    flush.on_panic(Duration::from_secs(5));

    assert!(std::thread::spawn(|| panic!("boom")).join().is_err());

    let request = runtime
        .block_on(async {
            let sent = rest.next("POST", "/bot1:T/sendMessage");
            tokio::time::timeout(Duration::from_secs(5), sent).await
        })
        .expect("a message within 5 s");
    let body: serde_json::Value = serde_json::from_str(&request.body).unwrap();
    let text = body["text"].as_str().unwrap();
    assert!(
        text.starts_with("cycle-demo\n[panic] panicked at examples/binance/tests/notify_panic.rs:")
            && text.ends_with(":\nboom"),
        "{text}"
    );
}
