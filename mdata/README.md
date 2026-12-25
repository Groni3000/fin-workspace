# mdata

Market-data record traits, on top of [`instrid`](../instrid) and
[`tradeprim`](../tradeprim).

Every data source has its own record format: vendor CSV, a Kafka JSON topic,
an aggregated bar. Code that *consumes* market data (a strategy, a simulated
executor, an aggregator) shouldn't care which one. `mdata` splits a record
into small capability traits, and consumers ask only for the ones they need:

| Trait | What the record can tell you |
|---|---|
| `HasTimestamp` | when it happened in UTC |
| `HasEnd` | when it's over: the first moment after it (extends `HasTimestamp`) |
| `HasLastPrice` | a single price (`HasTimestamp` + `last_price`) |
| `Candle` | open / high / low / close (extends `HasLastPrice` and `HasEnd`) |
| `HasVolume` | how much traded, as a `tradeprim::volume::Volume` |
| `HasInstrument` | which `Instrument` it belongs to |
| `HasSymbol` | a raw venue/vendor symbol not yet resolved to an `Instrument` |

A candle says itself when it ends, so nothing that reads it has to be told how long candles
are, and they needn't all be the same length. The one-minute candle of 09:29 ends at 09:30:00.
Whoever decodes a source sets the end: it adds the length to a source that gives only the
open, and a millisecond to one that gives the last millisecond (Binance's `09:29:59.999`).

`MarketData` is a fallible stream of such records. It's blanket-implemented
for any `Iterator<Item = Result<R, E>>`, so a reader only has to be an
iterator.

`Ohlcv` is a plain candle implementing `HasTimestamp`, `HasEnd`, `HasLastPrice` (its close),
`Candle` and `HasVolume`, for examples, tests and other hand-written data. It's built over a
range of time, `Ohlcv::new(start..end, …)`, and checks nothing (a `low` above the `high` is
stored as given). For a real data source, write your own record type and implement the traits:
what to check when a record is built is up to that type. `Ohlcv::seed` and `Ohlcv::merge`
build a longer candle out of shorter records, for aggregators.

Most formats name the instrument once (in the file name or the topic), not on
every row. `Tagged<R>` pairs a record with its instrument, which makes it
`HasInstrument` while carrying over everything the inner record already has.

`aggregation` turns shorter candles into longer ones, in the exchange's local time:
`CandleAggregator` (fixed intervals from a daily origin), `SessionAggregator` (one bar per
trading day of a `session::Session`, overnight ones included) and `WeekAggregator`
(Sunday-start weeks). A bar ends when it was meant to, not with its last record, so a record
that ends with it is known to be its last.

`session::Session` is a market's trading hours: the time zone, the open and close, any breaks
and the days that trade, all given by the caller.

`symbols::MdSymbols` is a source's naming: the name to ask it for an instrument by, and the
instrument a record's name stands for. Each source names instruments its own way; its reader
asks the naming, and the rest of the system sees only `Instrument`s. `instrid`'s
`SymbolTable` implements it.

## Example

```rust
use jiff::Timestamp;
use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use mdata::{HasInstrument, HasLastPrice, HasTimestamp, Tagged};
use tradeprim::{currency::Currency, price::Price};

/// A vendor format: knows its time and price, not its instrument.
#[derive(Debug)]
struct Trade {
    ts: Timestamp,
    px: Price,
}

impl HasTimestamp for Trade {
    fn timestamp(&self) -> Timestamp {
        self.ts
    }
}

impl HasLastPrice for Trade {
    fn last_price(&self) -> Price {
        self.px
    }
}

/// A consumer that works with any format providing these capabilities.
fn describe<R: HasLastPrice + HasInstrument>(r: &R) -> String {
    format!("{} @ {}", r.instrument(), r.last_price())
}

let spy = Instrument::Stock(Stock::new(
    Asset::new("SPY", AssetClass::Equity).unwrap(),
    Asset::new("USD", AssetClass::Currency).unwrap(),
    Mic::arcx(),
    Currency::usd().into(),
));
let trade = Trade {
    ts: Timestamp::UNIX_EPOCH,
    px: Price::from_str_unchecked("512.25"),
};

let tagged = Tagged::new(spy, trade);
assert_eq!(tagged.instrument(), spy);
assert_eq!(tagged.last_price(), Price::from_str_unchecked("512.25"));
assert_eq!(describe(&tagged), "Stock:Equity|SPY/Currency|USD@ARCX(USD) @ 512.25");
```
