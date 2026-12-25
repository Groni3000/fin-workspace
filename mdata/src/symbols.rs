//! What a market-data source calls an instrument. Each source names them its own way; the
//! reader asks its source's naming, the rest of the system sees only [`Instrument`]s.

use instrid::{instruments::Instrument, symbols::SymbolTable};

/// A market-data source's naming.
pub trait MdSymbols {
    /// The name to ask the source for `instrument` by: a symbol, a topic key, a file stem.
    /// `None` if the source doesn't carry it.
    fn symbol(&self, instrument: &Instrument) -> Option<String>;

    /// The instrument a record named `symbol` is for. `None` if the run doesn't read it.
    fn instrument(&self, symbol: &str) -> Option<Instrument>;
}

impl MdSymbols for SymbolTable {
    fn symbol(&self, instrument: &Instrument) -> Option<String> {
        self.name(instrument).map(str::to_owned)
    }

    fn instrument(&self, symbol: &str) -> Option<Instrument> {
        SymbolTable::instrument(self, symbol)
    }
}
