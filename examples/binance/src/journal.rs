//! What a run sent and holds, across restarts: a file per profile and strategy, rewritten whole
//! on every change.
//!
//! ```text
//! before an order goes out   → it's on record (if that fails, it doesn't go out)
//! each trade of it           → the position moves, the trade id is noted: counted once
//! when it ends               → off the record
//! at the next start          → each order still on record is settled (`settle`), and the
//!                              position goes back into the portfolio
//! ```

use std::collections::BTreeMap;
use std::fmt::Display;
use std::fs::{self, File, TryLockError};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;

use binance_sdk::spot::rest_api::RestApi;
use jiff::Timestamp;
use oms::OrderId;
use oms::fill::Fill;
use oms::holding::Holding;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use tradeprim::Side;
use tradeprim::position::Position;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;

use crate::account::OrderState;
use crate::executor;
use crate::instruments::{self, Listed};
use crate::user_stream::Trade;

/// An order's states once it's over, as Binance names them.
const ENDED: [&str; 5] = [
    "FILLED",
    "EXPIRED",
    "EXPIRED_IN_MATCH",
    "CANCELED",
    "REJECTED",
];

/// A run's journal, locked for the run: a second run on the same file can't open it.
#[derive(Debug)]
pub struct Journal {
    path: PathBuf,
    _lock: File,
    record: Record,
}

/// The file.
#[derive(Debug, Default, Serialize, Deserialize)]
struct Record {
    /// By symbol, what our fills add up to. Flat ones are left out.
    held: BTreeMap<String, Held>,
    /// Orders sent whose end we haven't seen, oldest first.
    sent: Vec<Sent>,
}

#[derive(Debug, Serialize, Deserialize)]
struct Held {
    /// Negative: short.
    #[serde(with = "signed")]
    position: Position,
    /// The fill that opened it: the portfolio gets it back as one fill of the whole position.
    #[serde(with = "text")]
    order: OrderId,
    /// The average price of the fills that built it.
    price: Price,
    #[serde(with = "text")]
    at: Timestamp,
}

#[derive(Debug, Serialize, Deserialize)]
struct Sent {
    #[serde(with = "text")]
    id: OrderId,
    symbol: String,
    #[serde(with = "SideDef")]
    side: Side,
    quantity: Quantity,
    /// By the queue's clock: the event it was sent on, up to about 2 s before it left.
    #[serde(with = "text")]
    sent_at: Timestamp,
    /// Binance's ids of its trades counted in `held`.
    trades: Vec<i64>,
}

impl Journal {
    /// Takes the lock (`path` with the extension `lock`), then reads `path`: if there's none,
    /// nothing is held or sent.
    pub fn open(path: &Path) -> Result<Self, String> {
        let at = |e: &dyn Display| format!("{}: {e}", path.display());
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir).map_err(|e| at(&e))?;
        }
        let lock = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(path.with_extension("lock"))
            .map_err(|e| at(&e))?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => return Err(at(&"in use by another run")),
            Err(TryLockError::Error(e)) => return Err(at(&e)),
        }
        let record: Record = match fs::read(path) {
            Ok(raw) => serde_json::from_slice(&raw).map_err(|e| at(&e))?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => Record::default(),
            Err(e) => return Err(at(&e)),
        };
        let symbols = record
            .held
            .keys()
            .chain(record.sent.iter().map(|s| &s.symbol));
        if let Some(symbol) = symbols
            .into_iter()
            .find(|s| instruments::by_symbol(s).is_none())
        {
            return Err(at(&format!("{symbol} is not listed")));
        }
        Ok(Self {
            path: path.to_path_buf(),
            _lock: lock,
            record,
        })
    }

    /// The orders on record: sent, and not known to be over.
    pub fn unsettled(&self) -> Vec<Unsettled> {
        self.record
            .sent
            .iter()
            .map(|sent| Unsettled {
                id: sent.id,
                listed: listed(&sent.symbol),
                sent_at: sent.sent_at,
            })
            .collect()
    }

    /// What we hold, for the portfolio: per instrument, one fill of the whole position, at its
    /// average price, with the order and time of the fill that opened it.
    pub fn held(&self) -> Vec<Fill> {
        self.record
            .held
            .iter()
            .filter_map(|(symbol, held)| {
                let (side, quantity) = match held.position {
                    Position::Flat => return None,
                    Position::Long(q) => (Side::Buy, q),
                    Position::Short(q) => (Side::Sell, q),
                };
                let instrument = listed(symbol).instrument;
                Some(Fill::new(
                    held.order, held.at, instrument, side, quantity, held.price,
                ))
            })
            .collect()
    }

    /// Order `id` is about to go out. If this fails, it mustn't: nothing would record it.
    pub fn sending(
        &mut self,
        id: OrderId,
        listed: &Listed,
        side: Side,
        quantity: Quantity,
        at: Timestamp,
    ) -> io::Result<()> {
        self.record.sent.push(Sent {
            id,
            symbol: listed.symbol.to_string(),
            side,
            quantity,
            sent_at: at,
            trades: Vec::new(),
        });
        let written = self.write();
        if written.is_err() {
            self.record.sent.pop();
        }
        written
    }

    /// A trade of an order on record: the position moves, once per trade. If writing fails,
    /// the next write carries it.
    ///
    /// # Panics
    ///
    /// If the order isn't on record: every order sent is.
    pub fn traded(&mut self, trade: &Trade) -> io::Result<()> {
        let fill = &trade.fill;
        let id = fill.order_id();
        let sent = self
            .record
            .sent
            .iter_mut()
            .find(|sent| sent.id == id)
            .unwrap_or_else(|| panic!("trade {} of order {id}, which isn't on record", trade.id));
        if sent.trades.contains(&trade.id) {
            return Ok(());
        }
        sent.trades.push(trade.id);
        let symbol = sent.symbol.clone();
        let before = self
            .record
            .held
            .get(&symbol)
            .map_or(Holding::FLAT, |h| Holding::new(h.position, h.price));
        let after = before.after(fill).expect("a position within u64 steps");
        let Some(price) = after.entry() else {
            self.record.held.remove(&symbol);
            return self.write();
        };
        match (before.position(), after.position()) {
            (Position::Long(_), Position::Long(_)) | (Position::Short(_), Position::Short(_)) => {
                let held = self.record.held.get_mut(&symbol).expect("held");
                held.position = after.position();
                held.price = price;
            }
            _ => {
                let held = Held {
                    position: after.position(),
                    order: id,
                    price,
                    at: fill.timestamp(),
                };
                self.record.held.insert(symbol, held);
            }
        }
        self.write()
    }

    /// Order `id` is over: off the record. If writing fails, the next write carries it.
    pub fn ended(&mut self, id: OrderId) -> io::Result<()> {
        let before = self.record.sent.len();
        self.record.sent.retain(|sent| sent.id != id);
        if self.record.sent.len() == before {
            return Ok(());
        }
        self.write()
    }

    /// Settles each order on record ([`settle`]): its trades not yet counted are counted, and
    /// it goes off the record. Returns what became of each.
    ///
    /// Fails if a lookup fails, if Binance still works an order (start again once it's over),
    /// or if the journal can't be written: then this run doesn't know what it holds. The
    /// orders settled before that stay settled.
    pub async fn restore(
        &mut self,
        client: &RestApi,
        wait_at_most: Duration,
    ) -> Result<Vec<(Unsettled, Settled)>, String> {
        let path = self.path.clone();
        let written = |e: io::Error| format!("{}: {e}", path.display());
        let mut settled = Vec::new();
        for order in self.unsettled() {
            let outcome = settle(client, &order, wait_at_most).await?;
            if let Settled::Found(state, trades) = &outcome {
                if !ENDED.contains(&state.status.as_str()) {
                    return Err(format!(
                        "order {} is still {} on Binance: start again once it's over",
                        order.id, state.status
                    ));
                }
                for trade in trades {
                    self.traded(trade).map_err(written)?;
                }
            }
            self.ended(order.id).map_err(written)?;
            settled.push((order, outcome));
        }
        Ok(settled)
    }

    /// To a file beside it, then renamed over it: a crash leaves the old file or the new one,
    /// never half of one.
    fn write(&self) -> io::Result<()> {
        let tmp = self.path.with_extension("tmp");
        let mut file = File::create(&tmp)?;
        file.write_all(&serde_json::to_vec_pretty(&self.record)?)?;
        file.sync_all()?;
        fs::rename(&tmp, &self.path)?;
        // The rename itself, through a power cut.
        match self.path.parent() {
            Some(dir) if !dir.as_os_str().is_empty() => File::open(dir)?.sync_all(),
            _ => Ok(()),
        }
    }
}

/// Checked when the journal was opened.
fn listed(symbol: &str) -> Listed {
    instruments::by_symbol(symbol).expect("listed")
}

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

#[derive(Serialize, Deserialize)]
#[serde(remote = "Side")]
enum SideDef {
    Buy,
    Sell,
}

/// As its text: `Display` out, `FromStr` in.
mod text {
    use super::*;

    pub fn serialize<T: Display, S: Serializer>(value: &T, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(value)
    }

    pub fn deserialize<'de, T, D>(d: D) -> Result<T, D::Error>
    where
        T: FromStr<Err: Display>,
        D: Deserializer<'de>,
    {
        String::deserialize(d)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

/// A position as a signed quantity: `0.0001` long, `-0.0001` short.
mod signed {
    use super::*;
    use tradeprim::position::NonZeroQuantity;

    pub fn serialize<S: Serializer>(position: &Position, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(position)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Position, D::Error> {
        let text = String::deserialize(d)?;
        let (short, quantity) = match text.strip_prefix('-') {
            Some(quantity) => (true, quantity),
            None => (false, text.as_str()),
        };
        let quantity: Quantity = quantity.parse().map_err(serde::de::Error::custom)?;
        let quantity = NonZeroQuantity::new(quantity)
            .ok_or_else(|| serde::de::Error::custom("a position held can't be 0"))?;
        Ok(if short {
            Position::Short(quantity)
        } else {
            Position::Long(quantity)
        })
    }
}
