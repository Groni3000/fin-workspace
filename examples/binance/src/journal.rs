//! What a run sent and holds, across restarts.

use std::time::Duration;

use binance_sdk::spot::rest_api::RestApi;
use jiff::Timestamp;
use oms::OrderId;

use crate::account::OrderState;
use crate::executor;
use crate::instruments::Listed;
use crate::user_stream::Trade;

/// An order a run sent and never learned the end of: the run stopped in between.
#[derive(Debug, Clone, Copy)]
pub struct Unsettled {
    pub id: OrderId,
    pub listed: Listed,
    /// When it was sent, by our clock.
    pub sent_at: Timestamp,
}

#[derive(Debug)]
pub enum Settled {
    /// Binance has it: where it stands, and its trades so far.
    Found(OrderState, Vec<Trade>),
    /// Binance didn't know it [`settle`]'s `wait_at_most` after it was sent: it was never placed.
    NeverPlaced,
}

/// What became of `order`, by asking Binance. With `wait_at_most` at 30 s, as live
/// ([`executor::RESOLVE_AT`]'s last):
///
/// ```text
/// sent at 12:00:00, no answer, power out
/// restart at 13:00:00
/// ask → found → Found (its trades go into the position)
///     → not found, sent ≥ 30 s ago → NeverPlaced (no wait: the deadline was 12:00:30)
///
/// sent at 12:00:00, no answer, the run stops
/// restart at 12:00:10
/// ask → found → Found
///     → not found, sent 10 s ago → wait until 12:00:30 → ask → found → Found
///                                                            → not found → NeverPlaced
/// ```
///
/// "Not found" is Binance's answer. A request that fails is retried, 3 tries per ask
/// (`executor::look_up`); if all 3 fail, nobody knows what became of the order, and a start
/// must not guess: `Err`.
pub async fn settle(
    client: &RestApi,
    order: &Unsettled,
    wait_at_most: Duration,
) -> Result<Settled, String> {
    let deadline = order
        .sent_at
        .checked_add(wait_at_most)
        .map_err(|e| e.to_string())?;
    loop {
        let asked_at = Timestamp::now();
        if let Some((state, trades)) = executor::look_up(client, &order.listed, order.id).await? {
            return Ok(Settled::Found(state, trades));
        }
        if asked_at >= deadline {
            return Ok(Settled::NeverPlaced);
        }
        let wait = deadline.duration_since(Timestamp::now());
        tokio::time::sleep(Duration::try_from(wait).unwrap_or_default()).await;
    }
}
