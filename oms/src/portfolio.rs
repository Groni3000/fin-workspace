use foldhash::{HashMap, HashMapExt};

use crate::{
    OrderId,
    fill::Fill,
    holding::Holding,
    order::{Order, Terminated},
};
use instrid::instruments::Instrument;
use tradeprim::position::Position;

#[derive(Debug)]
pub struct Portfolio {
    holdings: HashMap<Instrument, Holding>,
    fills: Vec<Fill>,
    orders_idx: HashMap<OrderId, usize>,
    orders: Vec<Order<Terminated>>,
}

impl Portfolio {
    pub fn position(&self, instrument: &Instrument) -> Position {
        self.holding(instrument).position()
    }

    /// What is held of `instrument`, and its entry: the average price of the fills that built
    /// it (see [`Holding::after`]).
    pub fn holding(&self, instrument: &Instrument) -> Holding {
        self.holdings.get(instrument).copied().unwrap_or_default()
    }

    /// # Panics
    ///
    /// If the position overflows.
    pub fn push_fill(&mut self, fill: Fill) {
        let holding = self.holdings.entry(fill.instrument()).or_default();
        *holding = holding.after(&fill).expect("Position overflow");
        self.fills.push(fill);
    }

    /// Holds `holding` of `instrument` from now on, whatever the fills so far add up to. The
    /// fills stay as they were.
    pub fn set_holding(&mut self, instrument: Instrument, holding: Holding) {
        self.holdings.insert(instrument, holding);
    }

    pub fn push_order(&mut self, order: Order<Terminated>) {
        self.orders_idx.insert(order.order_id(), self.orders.len());
        self.orders.push(order);
    }

    pub fn orders(&self) -> &[Order<Terminated>] {
        &self.orders
    }

    pub fn orders_idx(&self) -> &HashMap<OrderId, usize> {
        &self.orders_idx
    }
}

impl Default for Portfolio {
    fn default() -> Self {
        Self::new()
    }
}

impl Portfolio {
    pub fn new() -> Self {
        Self {
            holdings: HashMap::new(),
            fills: Vec::new(),
            orders_idx: HashMap::new(),
            orders: Vec::new(),
        }
    }

    /// Every instrument filled or set so far, flat ones included.
    pub fn holdings(&self) -> &HashMap<Instrument, Holding> {
        &self.holdings
    }

    pub fn fills(&self) -> &[Fill] {
        &self.fills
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
    use tradeprim::{Side, prelude::Currency, price::Price, quantity::Quantity};

    use super::*;
    use crate::order::OrderBuilder;

    fn stock(ticker: &str) -> Instrument {
        Instrument::Stock(Stock::new(
            Asset::new(ticker, AssetClass::Equity).unwrap(),
            Asset::new("USD", AssetClass::Currency).unwrap(),
            Mic::arcx(),
            Currency::usd().into(),
        ))
    }

    fn fill(instrument: Instrument, side: Side, qty: &str, price: &str) -> Fill {
        let qty = Quantity::from_str_unchecked(qty).non_zero().unwrap();
        let order = OrderBuilder::new(instrument, side, qty)
            .verify()
            .unwrap()
            .build();
        Fill::new(
            order.order_id(),
            Timestamp::UNIX_EPOCH,
            instrument,
            side,
            qty,
            Price::from_str_unchecked(price),
        )
    }

    /// Each instrument's holding, by ticker.
    fn held(pf: &Portfolio) -> Vec<String> {
        let mut held: Vec<String> = pf
            .holdings()
            .iter()
            .map(|(instrument, holding)| {
                let ticker = if *instrument == stock("SPY") {
                    "SPY"
                } else {
                    "QQQ"
                };
                format!("{ticker} {holding}")
            })
            .collect();
        held.sort();
        held
    }

    #[test]
    fn fills_build_each_instruments_holding_at_their_average() {
        let (spy, qqq) = (stock("SPY"), stock("QQQ"));
        let mut pf = Portfolio::new();
        pf.push_fill(fill(spy, Side::Buy, "1", "500"));
        pf.push_fill(fill(qqq, Side::Sell, "3", "400"));
        pf.push_fill(fill(spy, Side::Buy, "1", "501"));
        assert_eq!(held(&pf), ["QQQ -3 at 400", "SPY 2 at 500.5"]);
        assert_eq!(pf.position(&spy).to_string(), "2");
        assert_eq!(
            pf.holding(&spy).entry(),
            Some(Price::from_str_unchecked("500.5"))
        );
        assert_eq!(pf.fills().len(), 3);
    }

    #[test]
    fn a_reduce_keeps_the_entry_a_flip_starts_anew_and_flat_stays_listed() {
        let (spy, qqq) = (stock("SPY"), stock("QQQ"));
        let mut pf = Portfolio::new();
        pf.push_fill(fill(spy, Side::Buy, "2", "500"));
        pf.push_fill(fill(spy, Side::Sell, "1", "510"));
        pf.push_fill(fill(qqq, Side::Buy, "1", "400"));
        pf.push_fill(fill(qqq, Side::Sell, "3", "390"));
        assert_eq!(held(&pf), ["QQQ -2 at 390", "SPY 1 at 500"]);
        pf.push_fill(fill(spy, Side::Sell, "1", "520"));
        assert_eq!(held(&pf), ["QQQ -2 at 390", "SPY 0"]);
    }

    #[test]
    fn a_holding_set_replaces_what_the_fills_built() {
        let spy = stock("SPY");
        let mut pf = Portfolio::new();
        pf.push_fill(fill(spy, Side::Buy, "2", "500"));
        let venue = Holding::new(
            Position::Long(Quantity::from_str_unchecked("1").non_zero().unwrap()),
            Price::from_str_unchecked("498.25"),
        );
        pf.set_holding(spy, venue);
        assert_eq!(held(&pf), ["SPY 1 at 498.25"]);
        pf.push_fill(fill(spy, Side::Buy, "1", "499.75"));
        assert_eq!(held(&pf), ["SPY 2 at 499"]);
        assert_eq!(pf.fills().len(), 2);
    }

    #[test]
    fn an_instrument_never_traded_is_flat() {
        let pf = Portfolio::new();
        assert_eq!(pf.holding(&stock("SPY")), Holding::FLAT);
        assert_eq!(pf.position(&stock("SPY")), Position::Flat);
    }
}
