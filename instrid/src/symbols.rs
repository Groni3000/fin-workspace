//! What a venue or a data source calls an instrument, both ways.

use std::collections::HashMap;
use std::fmt;

use crate::instruments::Instrument;

/// Names and the instruments they stand for, built from the instruments a run uses. A name
/// alone can be ambiguous (`BTCV6` is October 2016 or October 2026); within the instruments
/// the table was built from, it isn't.
///
/// An instrument may have several names: the first inserted is the one to use, the others
/// map back to it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SymbolTable {
    names: HashMap<Instrument, String>,
    instruments: HashMap<String, Instrument>,
}

/// Two instruments under one name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Collision {
    pub name: String,
    pub held: Instrument,
    pub added: Instrument,
}

impl fmt::Display for Collision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} names both {} and {}",
            self.name, self.held, self.added
        )
    }
}

impl std::error::Error for Collision {}

impl SymbolTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds `name` for `instrument`. Refused if `name` already stands for another instrument.
    pub fn insert(&mut self, instrument: Instrument, name: &str) -> Result<(), Box<Collision>> {
        match self.instruments.get(name) {
            Some(held) if *held != instrument => {
                return Err(Box::new(Collision {
                    name: name.to_owned(),
                    held: *held,
                    added: instrument,
                }));
            }
            Some(_) => {}
            None => {
                self.instruments.insert(name.to_owned(), instrument);
            }
        }
        self.names
            .entry(instrument)
            .or_insert_with(|| name.to_owned());
        Ok(())
    }

    /// The name to use for `instrument`: the first one inserted.
    pub fn name(&self, instrument: &Instrument) -> Option<&str> {
        self.names.get(instrument).map(String::as_str)
    }

    pub fn instrument(&self, name: &str) -> Option<Instrument> {
        self.instruments.get(name).copied()
    }

    /// Every instrument the table names, in no particular order.
    pub fn instruments(&self) -> impl Iterator<Item = Instrument> + '_ {
        self.names.keys().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::{Collision, SymbolTable};
    use crate::prelude::{Asset, AssetClass, FuturesContract, Instrument, Mic, Tenor};

    fn btc(year: u16) -> Instrument {
        Instrument::Futures(
            FuturesContract::new(
                Asset::crypto("BTC").unwrap(),
                Asset::new("USD", AssetClass::Currency).unwrap(),
                Mic::xcme(),
                Asset::new("USD", AssetClass::Currency).unwrap(),
                year,
                Tenor::October,
                None,
            )
            .unwrap(),
        )
    }

    #[test]
    fn a_name_maps_both_ways() {
        let mut table = SymbolTable::new();
        table.insert(btc(2026), "BTCV6").unwrap();
        table.insert(btc(2027), "BTCV7").unwrap();
        assert_eq!(table.name(&btc(2026)), Some("BTCV6"));
        assert_eq!(table.instrument("BTCV6"), Some(btc(2026)));
        let mut all: Vec<_> = table.instruments().map(|i| i.to_string()).collect();
        all.sort();
        assert_eq!(all, [btc(2026).to_string(), btc(2027).to_string()]);
        assert_eq!(table.name(&btc(2028)), None);
        assert_eq!(table.instrument("BTCX6"), None);
    }

    /// The first name is the one to use; the second maps back too.
    #[test]
    fn a_second_name_is_an_alias() {
        let mut table = SymbolTable::new();
        table.insert(btc(2026), "BTCV6").unwrap();
        table.insert(btc(2026), "BTCV26").unwrap();
        assert_eq!(table.name(&btc(2026)), Some("BTCV6"));
        assert_eq!(table.instrument("BTCV26"), Some(btc(2026)));
        assert_eq!(table.instruments().collect::<Vec<_>>(), [btc(2026)]);
    }

    #[test]
    fn one_name_for_two_instruments_is_refused() {
        let mut table = SymbolTable::new();
        table.insert(btc(2016), "BTCV6").unwrap();
        let err = table.insert(btc(2026), "BTCV6").unwrap_err();
        assert_eq!(
            *err,
            Collision {
                name: "BTCV6".to_owned(),
                held: btc(2016),
                added: btc(2026),
            }
        );
        assert_eq!(table.instrument("BTCV6"), Some(btc(2016)));
        assert_eq!(table.name(&btc(2026)), None);
    }

    #[test]
    fn the_same_name_again_is_no_change() {
        let mut table = SymbolTable::new();
        table.insert(btc(2026), "BTCV6").unwrap();
        table.insert(btc(2026), "BTCV6").unwrap();
        assert_eq!(table.name(&btc(2026)), Some("BTCV6"));
    }
}
