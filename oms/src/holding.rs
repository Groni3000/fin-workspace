//! What is held of one instrument, and the price it was entered at.

use std::fmt;

use tradeprim::{
    position::{NonZeroQuantity, Position, PositionOverflow},
    price::Price,
};

use crate::fill::Fill;

/// A position, and its entry: the average price of the fills that built it, weighted by their
/// quantity. Flat has no entry; any other position has one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Holding {
    position: Position,
    entry: Option<Price>,
}

impl Holding {
    pub const FLAT: Self = Self {
        position: Position::Flat,
        entry: None,
    };

    /// `position` entered at `entry`. Flat whatever `entry` says.
    pub fn new(position: Position, entry: Price) -> Self {
        match position {
            Position::Flat => Self::FLAT,
            _ => Self {
                position,
                entry: Some(entry),
            },
        }
    }

    pub fn position(&self) -> Position {
        self.position
    }

    /// `None` exactly when flat.
    pub fn entry(&self) -> Option<Price> {
        self.entry
    }

    /// After `fill`. Adding to the position moves the entry to the average; reducing it keeps
    /// the entry; a fill that takes it off flat, or across it, is the new entry.
    pub fn after(self, fill: &Fill) -> Result<Self, PositionOverflow> {
        let added = fill.as_position();
        let position = (self.position + added)?;
        let same_side = matches!(
            (self.position, position),
            (Position::Long(_), Position::Long(_)) | (Position::Short(_), Position::Short(_))
        );
        let entry = match (self.entry, self.position, added) {
            (Some(entry), Position::Long(held), Position::Long(more))
            | (Some(entry), Position::Short(held), Position::Short(more)) => {
                average(entry, held, fill.price(), more)
            }
            (Some(entry), _, _) if same_side => entry,
            _ => fill.price(),
        };
        Ok(Self::new(position, entry))
    }
}

/// `a` for `qa` and `b` for `qb`: the price of all of it, to the nearest nano, a half away from
/// zero.
fn average(a: Price, qa: NonZeroQuantity, b: Price, qb: NonZeroQuantity) -> Price {
    let (qa, qb) = (i128::from(qa.value()), i128::from(qb.value()));
    let total = i128::from(a.value()) * qa + i128::from(b.value()) * qb;
    let all = qa + qb;
    let mut raw = total / all;
    if 2 * (total % all).abs() >= all {
        raw += total.signum();
    }
    i64::try_from(raw)
        .ok()
        .and_then(Price::new)
        .expect("an average lies between its prices")
}

/// `0`, or the position and its entry: `-2 at 7000.25`.
impl fmt::Display for Holding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.entry {
            None => write!(f, "{}", self.position),
            Some(entry) => write!(f, "{} at {entry}", self.position),
        }
    }
}

#[cfg(test)]
mod tests {
    use instrid::{
        asset::{Asset, AssetClass},
        instruments::{Instrument, Stock},
        mic::Mic,
    };
    use jiff::Timestamp;
    use tradeprim::{Side, prelude::Currency, quantity::Quantity};

    use super::*;
    use crate::order::OrderBuilder;

    fn spy() -> Instrument {
        Instrument::Stock(Stock::new(
            Asset::new("SPY", AssetClass::Equity).unwrap(),
            Asset::new("USD", AssetClass::Currency).unwrap(),
            Mic::arcx(),
            Currency::usd().into(),
        ))
    }

    fn fill(side: Side, qty: &str, price: &str) -> Fill {
        let qty = Quantity::from_str_unchecked(qty).non_zero().unwrap();
        let order = OrderBuilder::new(spy(), side, qty)
            .verify()
            .unwrap()
            .build();
        Fill::new(
            order.order_id(),
            Timestamp::UNIX_EPOCH,
            spy(),
            side,
            qty,
            Price::from_str_unchecked(price),
        )
    }

    fn after(fills: &[(Side, &str, &str)]) -> String {
        fills
            .iter()
            .fold(Holding::FLAT, |held, (side, qty, price)| {
                held.after(&fill(*side, qty, price)).unwrap()
            })
            .to_string()
    }

    #[test]
    fn the_fill_off_flat_is_the_entry() {
        assert_eq!(after(&[(Side::Buy, "2", "100")]), "2 at 100");
        assert_eq!(after(&[(Side::Sell, "1", "100")]), "-1 at 100");
    }

    /// One market order of 2 ES, filled in two pieces.
    #[test]
    fn fills_in_pieces_are_entered_at_their_average() {
        let pieces = [(Side::Buy, "1", "7000"), (Side::Buy, "1", "7000.25")];
        assert_eq!(after(&pieces), "2 at 7000.125");
        let short = [(Side::Sell, "1", "100"), (Side::Sell, "1", "101")];
        assert_eq!(after(&short), "-2 at 100.5");
    }

    #[test]
    fn the_average_is_weighted_by_quantity() {
        let fills = [(Side::Buy, "1", "100"), (Side::Buy, "3", "104")];
        assert_eq!(after(&fills), "4 at 103");
    }

    #[test]
    fn reducing_keeps_the_entry() {
        let reduce = [(Side::Buy, "2", "100"), (Side::Sell, "1", "95")];
        assert_eq!(after(&reduce), "1 at 100");
        let and_add = [
            (Side::Buy, "2", "100"),
            (Side::Sell, "1", "95"),
            (Side::Buy, "1", "110"),
        ];
        assert_eq!(after(&and_add), "2 at 105");
    }

    /// 100.000000000 once and 100.000000001 twice: 100.0000000006…, to the nearest nano.
    #[test]
    fn the_average_rounds_to_the_nearest_nano() {
        let fills = [(Side::Buy, "1", "100"), (Side::Buy, "2", "100.000000001")];
        assert_eq!(after(&fills), "3 at 100.000000001");
        let fills = [(Side::Buy, "2", "100"), (Side::Buy, "1", "100.000000001")];
        assert_eq!(after(&fills), "3 at 100");
        let fills = [(Side::Buy, "1", "-1"), (Side::Buy, "1", "-1.000000001")];
        assert_eq!(after(&fills), "2 at -1.000000001");
    }

    #[test]
    fn back_to_flat_has_no_entry() {
        let out = [(Side::Buy, "1", "100"), (Side::Sell, "1", "95")];
        assert_eq!(after(&out), "0");
        let held = Holding::FLAT
            .after(&fill(Side::Buy, "1", "100"))
            .unwrap()
            .after(&fill(Side::Sell, "1", "95"))
            .unwrap();
        assert_eq!(held, Holding::FLAT);
        assert_eq!(held.entry(), None);
    }

    #[test]
    fn a_fill_across_flat_is_the_new_entry() {
        let flip = [(Side::Buy, "1", "100"), (Side::Sell, "3", "95")];
        assert_eq!(after(&flip), "-2 at 95");
    }

    #[test]
    fn flat_takes_no_entry() {
        let held = Holding::new(Position::Flat, Price::from_str_unchecked("100"));
        assert_eq!(held, Holding::FLAT);
        assert_eq!(held.to_string(), "0");
    }
}
