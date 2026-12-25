//! What a venue calls an instrument and how it states prices. Each gateway knows its venue's;
//! the rest of the system sees only [`Instrument`]s and prices in its own units.

use instrid::{instruments::Instrument, symbols::SymbolTable};
use tradeprim::price::Price;

/// A venue's naming and price units, for its gateway.
pub trait VenueSymbols {
    /// What an order names: a symbol, or for some venues several fields.
    type Name;

    /// What the venue calls `instrument`. `None` if it can't be traded there.
    fn name(&self, instrument: &Instrument) -> Option<Self::Name>;

    /// The instrument `name` stands for, in what the venue reports.
    fn instrument(&self, name: &Self::Name) -> Option<Instrument>;

    /// A price the venue reports for `instrument`, in our units. `None` if it doesn't fit.
    fn price_from_venue(&self, instrument: &Instrument, price: Price) -> Option<Price>;

    /// A price of ours for `instrument`, in the venue's units. `None` if it doesn't fit.
    fn price_to_venue(&self, instrument: &Instrument, price: Price) -> Option<Price>;
}

/// A venue whose prices are in our units: names only.
impl VenueSymbols for SymbolTable {
    type Name = String;

    fn name(&self, instrument: &Instrument) -> Option<String> {
        SymbolTable::name(self, instrument).map(str::to_owned)
    }

    fn instrument(&self, name: &String) -> Option<Instrument> {
        SymbolTable::instrument(self, name)
    }

    fn price_from_venue(&self, _: &Instrument, price: Price) -> Option<Price> {
        Some(price)
    }

    fn price_to_venue(&self, _: &Instrument, price: Price) -> Option<Price> {
        Some(price)
    }
}

#[cfg(test)]
mod tests {
    use instrid::{
        prelude::{Asset, Crypto, Instrument, Mic},
        symbols::SymbolTable,
    };
    use tradeprim::price::Price;

    use super::VenueSymbols;

    fn eth_usdt() -> Instrument {
        Instrument::Crypto(
            Crypto::new(
                Asset::crypto("ETH").unwrap(),
                Asset::crypto("USDT").unwrap(),
                Mic::xcme(),
            )
            .unwrap(),
        )
    }

    #[test]
    fn a_table_names_both_ways_and_keeps_prices() {
        let mut table = SymbolTable::new();
        table.insert(eth_usdt(), "ETHUSDT").unwrap();
        let venue: &dyn VenueSymbols<Name = String> = &table;
        assert_eq!(venue.name(&eth_usdt()).as_deref(), Some("ETHUSDT"));
        assert_eq!(venue.instrument(&"ETHUSDT".to_owned()), Some(eth_usdt()));
        assert_eq!(venue.instrument(&"BTCUSDT".to_owned()), None);
        let price = Price::from_str_unchecked("2500.25");
        assert_eq!(venue.price_from_venue(&eth_usdt(), price), Some(price));
        assert_eq!(venue.price_to_venue(&eth_usdt(), price), Some(price));
    }
}
