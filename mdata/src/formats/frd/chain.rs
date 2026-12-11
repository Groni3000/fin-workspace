//! One file per contract, named like `RB_F26_1min.txt` (root, month code, two-digit year), read
//! as one stream for the whole futures chain. The names come from the caller's [`MdSymbols`];
//! [`FrdSymbols`] is FRD's own.

use std::{
    cmp::Reverse,
    collections::BinaryHeap,
    fmt::Display,
    fs::File,
    io::{BufRead, BufReader},
    path::PathBuf,
};

use crate::{HasTimestamp, Ohlcv, Tagged, symbols::MdSymbols};
use futchain::FutChain;
use instrid::{
    instruments::{FuturesContract, Instrument},
    tenor::Tenor,
};
use jiff::Timestamp;

use super::{ParseError, parse_line};

// --------------
// --- Errors ---
// --------------
#[derive(Debug)]
pub enum ReadError {
    Io(std::io::Error),
    Parse(ParseError),
    /// The naming has no name for a contract of the chain.
    Unnamed(FuturesContract),
}

impl Display for ReadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(e) => write!(f, "IO error: {}", e),
            Self::Parse(e) => write!(f, "Parse error: {}", e),
            Self::Unnamed(contract) => write!(f, "no file name for {}", contract),
        }
    }
}

impl std::error::Error for ReadError {}

impl From<std::io::Error> for ReadError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

impl From<ParseError> for ReadError {
    fn from(e: ParseError) -> Self {
        Self::Parse(e)
    }
}

// ---------------
// --- Structs ---
// ---------------

/// One contract's file, with its next candle read ahead so the merge can compare timestamps.
#[derive(Debug)]
struct Leg {
    contract: FuturesContract,
    reader: BufReader<File>,
    buffer: String,
    pending: Option<Ohlcv>,
}

impl Leg {
    /// `Ok(None)` at end of file. Blank lines are skipped.
    fn read_candle(&mut self) -> Result<Option<Ohlcv>, ReadError> {
        loop {
            self.buffer.clear();
            if self.reader.read_line(&mut self.buffer)? == 0 {
                return Ok(None);
            }
            if self.buffer.trim().is_empty() {
                continue;
            }

            return Ok(Some(parse_line(&self.buffer)?));
        }
    }
}

/// Merges every contract file in the chain into one (timestamp, earlies_expiry)-ordered stream.
#[derive(Debug)]
pub struct ChainReader<'a> {
    legs: Vec<Leg>,
    /// Min-heap of `(next timestamp, leg index)`.
    queue: BinaryHeap<Reverse<(Timestamp, usize)>>,
    /// Leg that produced the last record and still owes a read-ahead.
    refill: Option<usize>,
    chain: FutChain<'a>,
    dir: PathBuf,
}

impl<'a> ChainReader<'a> {
    /// Reads `<symbol>_1min.txt` in `dir` for each contract of `chain`, from its current one
    /// on, the symbol as `symbols` names the contract.
    pub fn new(
        mut chain: FutChain<'a>,
        dir: PathBuf,
        symbols: &impl MdSymbols,
    ) -> Result<Self, ReadError> {
        let mut legs = Vec::new();
        loop {
            let contract = *chain.contract();
            let stem = symbols
                .symbol(&Instrument::Futures(contract))
                .ok_or(ReadError::Unnamed(contract))?;
            let path = dir.join(format!("{stem}_1min.txt"));
            // The first file must exist; the chain ends at the first gap after it.
            if !legs.is_empty() && !path.is_file() {
                break;
            }
            legs.push(Leg {
                contract: *chain.contract(),
                reader: BufReader::new(File::open(&path)?),
                buffer: String::new(),
                pending: None,
            });
            chain.advance();
        }
        chain.retreat_by(legs.len());

        let mut queue = BinaryHeap::with_capacity(legs.len());
        for (idx, leg) in legs.iter_mut().enumerate() {
            if let Some(candle) = leg.read_candle()? {
                queue.push(Reverse((candle.timestamp(), idx)));
                leg.pending = Some(candle);
            }
        }

        Ok(Self {
            legs,
            queue,
            refill: None,
            chain,
            dir,
        })
    }

    pub fn chain(&self) -> &FutChain<'a> {
        &self.chain
    }

    pub fn dir(&self) -> &PathBuf {
        &self.dir
    }

    pub fn contracts(&self) -> impl Iterator<Item = &FuturesContract> {
        self.legs.iter().map(|leg| &leg.contract)
    }
}

/// FRD's names for one product's contracts, the file stems: `<root>_<month code><yy>`, e.g.
/// `RB_F26`. FRD names a product by its exchange code, which is not always the contract's
/// base (the British pound future is `6B`, its base `GBP`), so the root is given. `product` is
/// any contract of the product: the others are named from it, and a contract with a day is not
/// named. A two-digit year is read as the year closest to `product`'s.
#[derive(Debug, Clone)]
pub struct FrdSymbols {
    root: String,
    product: FuturesContract,
}

impl FrdSymbols {
    pub fn new(root: &str, product: FuturesContract) -> Self {
        Self {
            root: root.to_owned(),
            product,
        }
    }

    fn of_product(&self, contract: &FuturesContract) -> bool {
        self.product
            .with_year_tenor(contract.year(), contract.tenor())
            .is_ok_and(|named| named == *contract)
    }
}

impl MdSymbols for FrdSymbols {
    fn symbol(&self, instrument: &Instrument) -> Option<String> {
        match instrument {
            Instrument::Futures(contract) if self.of_product(contract) => Some(format!(
                "{}_{}{:02}",
                self.root,
                contract.tenor().code(),
                contract.year() % 100
            )),
            _ => None,
        }
    }

    fn instrument(&self, symbol: &str) -> Option<Instrument> {
        let rest = symbol.strip_prefix(&self.root)?.strip_prefix('_')?;
        let mut chars = rest.chars();
        let code = chars.next()?;
        let yy = chars.as_str();
        if yy.len() != 2 || !yy.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let yy: i32 = yy.parse().ok()?;
        let tenor = (1..=12)
            .filter_map(Tenor::from_ordinal)
            .find(|tenor| *tenor.code() == code)?;
        let near = i32::from(self.product.year());
        let year = [-100, 0, 100]
            .map(|shift| near - near.rem_euclid(100) + yy + shift)
            .into_iter()
            .min_by_key(|year| (year - near).abs())?;
        let year = u16::try_from(year).ok()?;
        self.product
            .with_year_tenor(year, tenor)
            .ok()
            .map(Instrument::Futures)
    }
}

impl<'a> Iterator for ChainReader<'a> {
    type Item = Result<Tagged<Ohlcv>, ReadError>;

    /// Returns None when every file is exhausted.
    fn next(&mut self) -> Option<Self::Item> {
        // Deferred so a read error surfaces without swallowing the record already emitted.
        if let Some(idx) = self.refill.take() {
            match self.legs[idx].read_candle() {
                Ok(Some(candle)) => {
                    self.queue.push(Reverse((candle.timestamp(), idx)));
                    self.legs[idx].pending = Some(candle);
                }
                Ok(None) => {}
                Err(e) => return Some(Err(e)),
            }
        }

        let Reverse((_, idx)) = self.queue.pop()?;
        let leg = &mut self.legs[idx];
        let candle = leg
            .pending
            .take()
            .expect("a queued leg always holds a candle");
        let instrument = Instrument::Futures(leg.contract);
        self.refill = Some(idx);

        Some(Ok(Tagged::new(instrument, candle)))
    }
}

#[cfg(test)]
mod tests {
    use std::{fs, path::PathBuf};

    use futchain::{FutChain, ListedTenors};
    use instrid::prelude::{Asset, FuturesContract, Instrument, Mic, Tenor};
    use tradeprim::currency::Currency;

    use super::{ChainReader, FrdSymbols, ReadError};
    use crate::{HasInstrument, HasTimestamp, symbols::MdSymbols};

    fn gbp(year: u16, tenor: Tenor) -> FuturesContract {
        FuturesContract::new(
            Currency::gbp().into(),
            Currency::usd().into(),
            Mic::xcme(),
            Currency::usd().into(),
            year,
            tenor,
            None,
        )
        .unwrap()
    }

    fn pound() -> FrdSymbols {
        FrdSymbols::new("6B", gbp(2026, Tenor::March))
    }

    #[test]
    fn a_contract_is_named_by_root_month_code_and_two_digit_year() {
        let named = pound().symbol(&Instrument::Futures(gbp(2027, Tenor::January)));
        assert_eq!(named.as_deref(), Some("6B_F27"));
        let named = pound().symbol(&Instrument::Futures(gbp(2108, Tenor::December)));
        assert_eq!(named.as_deref(), Some("6B_Z08"));
    }

    /// Another product is not FRD's `6B`, though it has the same month and year.
    #[test]
    fn another_product_has_no_name() {
        let euro = FuturesContract::new(
            Currency::eur().into(),
            Currency::usd().into(),
            Mic::xcme(),
            Currency::usd().into(),
            2026,
            Tenor::March,
            None,
        )
        .unwrap();
        assert_eq!(pound().symbol(&Instrument::Futures(euro)), None);
        let btc = Asset::crypto("BTC").unwrap();
        let other = gbp(2026, Tenor::March);
        let crypto = FuturesContract::new(
            btc,
            *other.price_quotation(),
            Mic::xcme(),
            *other.settlement(),
            2026,
            Tenor::March,
            None,
        )
        .unwrap();
        assert_eq!(pound().symbol(&Instrument::Futures(crypto)), None);
    }

    #[test]
    fn a_name_maps_back_to_the_year_closest_to_the_product() {
        let back = |name: &str| pound().instrument(name);
        assert_eq!(
            back("6B_F27"),
            Some(Instrument::Futures(gbp(2027, Tenor::January)))
        );
        assert_eq!(
            back("6B_Z08"),
            Some(Instrument::Futures(gbp(2008, Tenor::December)))
        );
        // 2026 + 50 and 2026 - 50 are as far: the earlier one.
        assert_eq!(
            back("6B_H76"),
            Some(Instrument::Futures(gbp(1976, Tenor::March)))
        );
        assert_eq!(
            back("6B_H75"),
            Some(Instrument::Futures(gbp(2075, Tenor::March)))
        );
        let late = FrdSymbols::new("6B", gbp(2095, Tenor::March));
        assert_eq!(
            late.instrument("6B_F03"),
            Some(Instrument::Futures(gbp(2103, Tenor::January)))
        );
    }

    #[test]
    fn a_name_not_in_the_pattern_maps_to_nothing() {
        for name in [
            "GBP_F27", "6B_F2", "6B_F270", "6B_A27", "6BF27", "6B_F2x", "6B_",
        ] {
            assert_eq!(pound().instrument(name), None, "{name}");
        }
    }

    /// A fresh directory with these files in it.
    fn files(test: &str, contents: &[(&str, &str)]) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("mdata-frd-chain-{test}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        for (name, text) in contents {
            fs::write(dir.join(name), text).unwrap();
        }
        dir
    }

    /// The pound's files are `6B_…`, not `GBP_…`: the names come from the naming given, and
    /// the chain ends at the first contract without a file.
    #[test]
    fn the_chain_is_read_from_the_files_the_naming_names() {
        let dir = files(
            "named",
            &[
                (
                    "6B_H26_1min.txt",
                    "2026-03-02 09:30:00,1.25,1.26,1.24,1.25,10\n2026-03-02 09:32:00,1.25,1.26,1.24,1.25,10\n",
                ),
                (
                    "6B_J26_1min.txt",
                    "2026-03-02 09:31:00,1.26,1.27,1.25,1.26,5\n",
                ),
                (
                    "6B_M26_1min.txt",
                    "2026-03-02 09:30:00,1.27,1.28,1.26,1.27,1\n",
                ),
                ("GBP_H26_1min.txt", "not a candle\n"),
            ],
        );
        let listing = ListedTenors::monthly();
        let chain = FutChain::new(gbp(2026, Tenor::March), &listing).unwrap();
        let read: Vec<_> = ChainReader::new(chain, dir.clone(), &pound())
            .unwrap()
            .map(|record| {
                let record = record.unwrap();
                (
                    record.timestamp().to_string(),
                    record.instrument().to_string(),
                )
            })
            .collect();
        let h26 = Instrument::Futures(gbp(2026, Tenor::March)).to_string();
        let j26 = Instrument::Futures(gbp(2026, Tenor::April)).to_string();
        assert_eq!(
            read,
            [
                ("2026-03-02T14:30:00Z".to_owned(), h26.clone()),
                ("2026-03-02T14:31:00Z".to_owned(), j26),
                ("2026-03-02T14:32:00Z".to_owned(), h26),
            ]
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_contract_the_naming_cannot_name_is_an_error() {
        let dir = files("unnamed", &[]);
        let listing = ListedTenors::monthly();
        let chain = FutChain::new(gbp(2026, Tenor::March), &listing).unwrap();
        let euro_only = FrdSymbols::new(
            "6E",
            FuturesContract::new(
                Currency::eur().into(),
                Currency::usd().into(),
                Mic::xcme(),
                Currency::usd().into(),
                2026,
                Tenor::March,
                None,
            )
            .unwrap(),
        );
        let err = ChainReader::new(chain, dir.clone(), &euro_only).unwrap_err();
        assert!(matches!(err, ReadError::Unnamed(contract) if contract == gbp(2026, Tenor::March)));
        fs::remove_dir_all(dir).unwrap();
    }
}
