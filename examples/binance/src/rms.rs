//! Binance spot's rules, on top of any [`Rms`].

use std::cell::RefCell;

use foldhash::{HashSet, HashSetExt};
use instrid::instruments::Instrument;
use instrid::spec::Spec;
use oms::EXEC_TARGET;
use oms::order::{New, Order};
use oms::portfolio::Portfolio;
use oms::rms::Rms;
use tradeprim::position::Position;
use tradeprim::quantity::Quantity;

use crate::instruments::Listed;

/// Asks `inner` first, then keeps the position to what Binance spot can do with a shared
/// account:
///
/// - Never below zero. A sale needs only the account to hold the coins, and it holds more than
///   our fills: below zero, the strategy would sell what it never bought.
/// - A whole number of steps, rounded toward zero. Our fills are whole steps, so every order the
///   OMS makes from it is too, and a position between two steps sends nothing again and again.
/// - None on an instrument that isn't listed.
pub struct BinanceRms<R> {
    inner: R,
    listed: Vec<Listed>,
    /// Instruments the strategy wants short: logged as that starts and stops, not on every event.
    short_wanted: RefCell<HashSet<Instrument>>,
}

impl<R> BinanceRms<R> {
    pub fn new(inner: R, listed: Vec<Listed>) -> Self {
        Self {
            inner,
            listed,
            short_wanted: RefCell::new(HashSet::new()),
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
        self.inner.approve_order(order, pf)
    }
}
