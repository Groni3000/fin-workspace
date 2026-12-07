//! Binance spot's rules, on top of any [`Rms`].

use std::cell::RefCell;
use std::fmt::{self, Display};
use std::rc::Rc;

use binance_sdk::spot::rest_api::{AccountCommissionParams, AccountCommissionResponse, RestApi};
use foldhash::{HashMap, HashMapExt, HashSet, HashSetExt};
use instrid::instruments::Instrument;
use instrid::prelude::TradedInstrument;
use instrid::spec::Spec;
use oms::EXEC_TARGET;
use oms::order::{New, Order};
use oms::portfolio::Portfolio;
use oms::rms::Rms;
use rust_decimal::Decimal;
use tradeprim::Side;
use tradeprim::position::Position;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;

use crate::account;
use crate::instruments::Listed;
use crate::orders::{BoxError, show};
use crate::user_stream::Free;

/// Asks `inner` first, then keeps to what Binance spot can do with a shared account.
///
/// The position:
/// - Never below zero. A sale needs only the account to hold the coins, and it holds more than
///   our fills: below zero, the strategy would sell what it never bought.
/// - A whole number of steps, rounded toward zero. Our fills are whole steps, so every order the
///   OMS makes from it is too, and a position between two steps sends nothing again and again.
/// - None on an instrument that isn't listed.
///
/// Orders are refused, without asking Binance, when Binance would turn them down or when our
/// position would drift from our fills: see [`Refusal`]. The OMS asks again on the next event.
pub struct BinanceRms<R> {
    inner: R,
    listed: Vec<Listed>,
    observed: Observed,
    /// The least free BNB to buy with; `None` where fees aren't charged ([`bnb_minimum`]).
    bnb_min: Option<Quantity>,
    /// Instruments the strategy wants short: logged as that starts and stops, not on every event.
    short_wanted: RefCell<HashSet<Instrument>>,
    /// Why orders on an instrument are refused, logged as it starts and changes (an error) and stops.
    refusing: RefCell<HashMap<Instrument, Refusal>>,
}

/// Why [`BinanceRms`] refuses an order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// The run is halted: no sign of life from Binance's market data.
    Halted,
    NotListed,
    /// On a pair that buys or sells BNB: its fee is paid in BNB, the asset it trades, so a fill
    /// doesn't move the balance by its quantity. BNB is the fee reserve, bought by hand.
    FeeAsset,
    /// Above the max quantity of a market order.
    AboveMax,
    /// A buy while free BNB is below the minimum: its fee would come out of what we buy. A sell's
    /// fee comes out of the quote, which doesn't move our position, so sells go on.
    LowBnb,
    /// No price seen yet to judge the notional by.
    NoPrice,
    /// Worth less than the minimum notional at the last price. Binance judges by an average of
    /// the last few minutes, so near the minimum it may still turn an order down.
    BelowMinNotional,
}

impl Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Halted => "halted, no sign of life from Binance",
            Self::NotListed => "not listed",
            Self::FeeAsset => "BNB pays the fees, it isn't traded",
            Self::AboveMax => "above the max quantity of a market order",
            Self::LowBnb => "BNB below the minimum, a buy's fee would come out of what it buys",
            Self::NoPrice => "no price seen yet",
            Self::BelowMinNotional => "worth less than the minimum notional",
        })
    }
}

impl<R> BinanceRms<R> {
    pub fn new(
        inner: R,
        listed: Vec<Listed>,
        observed: Observed,
        bnb_min: Option<Quantity>,
    ) -> Self {
        Self {
            inner,
            listed,
            observed,
            bnb_min,
            short_wanted: RefCell::new(HashSet::new()),
            refusing: RefCell::new(HashMap::new()),
        }
    }

    fn short_wanted(&self, instrument: &Instrument, wanted: Option<Position>) {
        let mut short = self.short_wanted.borrow_mut();
        match wanted {
            Some(want) if short.insert(*instrument) => {
                tracing::warn!(target: EXEC_TARGET, %instrument, ?want, "short wanted on spot, kept at zero");
            }
            None if short.remove(instrument) => {
                tracing::info!(target: EXEC_TARGET, %instrument, "no longer wants short");
            }
            _ => {}
        }
    }

    fn refusal(&self, order: &Order<New>) -> Option<Refusal> {
        if self.observed.halted() {
            return Some(Refusal::Halted);
        }
        let instrument = order.instrument();
        let Some(listed) = self.listed.iter().find(|l| l.instrument == instrument) else {
            return Some(Refusal::NotListed);
        };
        if instrument.base().name() == "BNB" {
            return Some(Refusal::FeeAsset);
        }
        let quantity = order.quantity().qty();
        if quantity > listed.spec.max_quantity() {
            return Some(Refusal::AboveMax);
        }
        if let Some(min) = self.bnb_min
            && order.side() == Side::Buy
            && self.observed.bnb().is_none_or(|free| free < min)
        {
            return Some(Refusal::LowBnb);
        }
        let Some(price) = self.observed.price(&instrument) else {
            return Some(Refusal::NoPrice);
        };
        (quantity * price < listed.min_notional).then_some(Refusal::BelowMinNotional)
    }
}

impl<R: Rms> Rms for BinanceRms<R> {
    fn trading_allowed(&self, pf: &Portfolio) -> bool {
        self.inner.trading_allowed(pf)
    }

    fn clamp_position(&self, instrument: &Instrument, want: Position, pf: &Portfolio) -> Position {
        let want = self.inner.clamp_position(instrument, want, pf);
        let Some(listed) = self.listed.iter().find(|l| l.instrument == *instrument) else {
            return Position::Flat;
        };
        let long = match want {
            Position::Short(_) => {
                self.short_wanted(instrument, Some(want));
                return Position::Flat;
            }
            Position::Flat => {
                self.short_wanted(instrument, None);
                return Position::Flat;
            }
            Position::Long(quantity) => {
                self.short_wanted(instrument, None);
                quantity.value()
            }
        };
        let step = listed.spec.step_qty().step().value();
        Quantity::new(long / step * step)
            .and_then(Quantity::non_zero)
            .map_or(Position::Flat, Position::Long)
    }

    fn approve_order(&self, order: &Order<New>, pf: &Portfolio) -> bool {
        if !self.inner.approve_order(order, pf) {
            return false;
        }
        let instrument = order.instrument();
        let refusal = self.refusal(order);
        let mut refusing = self.refusing.borrow_mut();
        match refusal {
            Some(refusal) => {
                if refusing.insert(instrument, refusal) != Some(refusal) {
                    tracing::error!(target: EXEC_TARGET,
                        %instrument,
                        side = ?order.side(),
                        quantity = %order.quantity().qty(),
                        price = %or_none(self.observed.price(&instrument)),
                        bnb = %or_none(self.observed.bnb()),
                        "orders refused: {refusal}"
                    );
                }
                false
            }
            None => {
                if refusing.remove(&instrument).is_some() {
                    tracing::info!(target: EXEC_TARGET, %instrument, "orders approved again");
                }
                true
            }
        }
    }
}

/// `value` as a person reads it, or "none".
fn or_none(value: Option<impl Display>) -> String {
    value.map_or_else(|| "none".to_string(), |value| value.to_string())
}

/// What the queue has seen that [`BinanceRms`] needs and the portfolio doesn't hold: the last
/// price of each instrument, the free BNB, and whether the run is halted. Shared between the
/// two on the engine thread.
#[derive(Clone, Default)]
pub struct Observed(Rc<RefCell<Seen>>);

#[derive(Default)]
struct Seen {
    prices: HashMap<Instrument, Price>,
    bnb: Option<Quantity>,
    halted: bool,
}

impl Observed {
    pub fn set_price(&self, instrument: Instrument, price: Price) {
        self.0.borrow_mut().prices.insert(instrument, price);
    }

    pub fn set_bnb(&self, free: Quantity) {
        self.0.borrow_mut().bnb = Some(free);
    }

    /// Takes the free BNB from an `outboundAccountPosition`, if it lists BNB.
    pub fn on_balances(&self, free: &[Free]) {
        if let Some(bnb) = free.iter().find(|f| f.asset == "BNB") {
            tracing::debug!("free BNB: {}", bnb.amount);
            self.set_bnb(bnb.amount);
        }
    }

    pub fn price(&self, instrument: &Instrument) -> Option<Price> {
        self.0.borrow().prices.get(instrument).copied()
    }

    pub fn bnb(&self) -> Option<Quantity> {
        self.0.borrow().bnb
    }

    pub fn set_halted(&self, halted: bool) {
        self.0.borrow_mut().halted = halted;
    }

    pub fn halted(&self) -> bool {
        self.0.borrow().halted
    }
}

/// The least free BNB to start a run with, and to buy with while it runs, where fees are charged.
pub const BNB_MIN: &str = "0.01";

/// The BNB minimum for [`BinanceRms`], checked at startup: `None` where no fees are charged.
/// Where they are, they must be paid in BNB ([`bnb_needed`]) and free BNB must be at least `min`;
/// that amount goes into `observed`.
pub async fn bnb_minimum(
    client: &RestApi,
    listed: &[Listed],
    min: Quantity,
    observed: &Observed,
) -> Result<Option<Quantity>, BoxError> {
    let mut commissions = Vec::new();
    for l in listed {
        let params = AccountCommissionParams::builder(l.symbol.to_string()).build()?;
        commissions.push(client.account_commission(params).await?.data().await?);
    }
    if !bnb_needed(&commissions)? {
        return Ok(None);
    }
    let free = account::balances(client)
        .await?
        .into_iter()
        .find(|b| b.name == "BNB")
        .map_or(Quantity::ZERO, |b| b.free);
    if free < min {
        return Err(format!("{free} BNB free, below the minimum {min}").into());
    }
    observed.set_bnb(free);
    Ok(Some(min))
}

/// Whether any symbol charges a fee (taker, as our market orders are: standard, special and tax
/// add up). Each that does must have Binance take it in BNB: without that, it comes out of what
/// we buy, and our position drifts from our fills.
pub fn bnb_needed(commissions: &[AccountCommissionResponse]) -> Result<bool, String> {
    let mut needed = false;
    for c in commissions {
        let symbol = show(&c.symbol);
        let rate = |kind: &str, taker: Option<&str>| -> Result<Decimal, String> {
            taker
                .unwrap_or_default()
                .parse()
                .map_err(|e| format!("{symbol}: {kind} taker commission {taker:?}: {e}"))
        };
        let standard = c
            .standard_commission
            .as_ref()
            .and_then(|s| s.taker.as_deref());
        let special = c
            .special_commission
            .as_ref()
            .and_then(|s| s.taker.as_deref());
        let tax = c.tax_commission.as_ref().and_then(|s| s.taker.as_deref());
        let taker = rate("standard", standard)?
            + rate("special", special.or(Some("0")))?
            + rate("tax", tax.or(Some("0")))?;
        if taker.is_zero() {
            continue;
        }
        let discount = c.discount.as_deref();
        let in_bnb = discount.is_some_and(|d| {
            d.enabled_for_account == Some(true)
                && d.enabled_for_symbol == Some(true)
                && d.discount_asset.as_deref() == Some("BNB")
        });
        if !in_bnb {
            return Err(format!(
                "{symbol}: a {taker} fee is charged and not paid in BNB ({discount:?})"
            ));
        }
        needed = true;
    }
    Ok(needed)
}
