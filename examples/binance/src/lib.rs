//! Live trading on Binance Spot.

pub mod account;
pub mod backtest;
pub mod bridge;
pub mod executor;
pub mod feed;
pub mod follow;
pub mod gap;
pub mod instruments;
pub mod journal;
pub mod kline;
pub mod live;
pub mod notify;
pub mod orders;
pub mod profile;
pub mod rms;
pub mod startup;
pub mod strategies;
pub mod user_feed;
pub mod user_stream;

pub use panic::log_panics;

mod panic {
    /// Sends every panic to the log as well as to stderr, on one line: where, what, and on
    /// which thread.
    ///
    /// With Telegram on, the line goes to the chat too ([`crate::notify::Flush::on_panic`] waits
    /// for it). A panic — a broken invariant in a strategy, a feed's thread dying — otherwise
    /// goes to stderr only, outside the log. The previous hook still runs, so stderr keeps the
    /// usual message and backtrace.
    pub fn log_panics() {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let message = info
                .payload()
                .downcast_ref::<&str>()
                .map(|s| (*s).to_owned())
                .or_else(|| info.payload().downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "non-string panic payload".to_owned());
            let location = info
                .location()
                .map_or_else(|| "?".to_owned(), ToString::to_string);
            let thread = std::thread::current().name().map(str::to_owned);
            tracing::error!(thread, "panicked at {location}: {message}");
            previous(info);
        }));
    }
}

use std::time::{SystemTime, UNIX_EPOCH};

use binance_sdk::config::{
    ConfigurationRestApi, ConfigurationWebsocketApi, ConfigurationWebsocketStreams,
};
use binance_sdk::spot::websocket_api::WebsocketApiHandle;
use binance_sdk::spot::websocket_streams::WebsocketStreamsHandle;
use binance_sdk::spot::{SpotRestApi, SpotWsApi, SpotWsStreams, rest_api::RestApi};
use serde::Deserialize;

/// Which Binance deployment to talk to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Env {
    /// Prices and order books independent of the real market.
    Testnet,
    /// Prices and order books close to the real market.
    Demo,
    /// Real money.
    Live,
}

impl Env {
    /// A REST client for this environment's URL.
    pub fn rest(self, config: ConfigurationRestApi) -> RestApi {
        match self {
            Env::Testnet => SpotRestApi::testnet(config),
            Env::Demo => SpotRestApi::demo(config),
            Env::Live => SpotRestApi::production(config),
        }
    }

    /// A WebSocket API client (requests, and the account's own events) for this environment's URL.
    pub fn ws_api(self, config: ConfigurationWebsocketApi) -> WebsocketApiHandle {
        match self {
            Env::Testnet => SpotWsApi::testnet(config),
            Env::Demo => SpotWsApi::demo(config),
            Env::Live => SpotWsApi::production(config),
        }
    }

    /// A market-data streams client for this environment's URL.
    pub fn streams(self, config: ConfigurationWebsocketStreams) -> WebsocketStreamsHandle {
        match self {
            Env::Testnet => SpotWsStreams::testnet(config),
            Env::Demo => SpotWsStreams::demo(config),
            Env::Live => SpotWsStreams::production(config),
        }
    }
}

/// Binance's clock and ours, in ms since the Unix epoch. Ours is taken halfway through the
/// request, so the network delay cancels out of the difference.
pub async fn clocks(
    client: &RestApi,
) -> Result<(i64, i64), Box<dyn std::error::Error + Send + Sync>> {
    let sent = SystemTime::now().duration_since(UNIX_EPOCH)?.as_millis() as i64;
    let server = client
        .time()
        .await?
        .data()
        .await?
        .server_time
        .ok_or("no serverTime")?;
    let received = SystemTime::now().duration_since(UNIX_EPOCH)?.as_millis() as i64;
    Ok((server, (sent + received) / 2))
}
