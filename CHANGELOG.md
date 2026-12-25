# Changelog

## 0.3.0

Instruments can be crypto: assets are an enum with an ISO-checked currency, instruments settle in
an `Asset`, money is tagged with that asset, and a spot pair is a new `Instrument::Crypto`.

The loop can drive a live strategy: timers, what the venue says we hold, markets that close and
open, a wait after each reject, and `engine::liveness` to say whether a feed can be traded on. A
candle says when it ends, sessions are a type of their own, and an executor says which records it
fills on. Log lines carry the span of the last market data.

### Whole workspace

- All crates are `0.3.0`, from one `[workspace.package]` version: they are released together,
  changed or not.
- `tradeprim` and `instrid` depend on `foldhash` (no dependencies of its own) for their registry
  tables.
- Benchmarks: `cargo bench -p tradeprim --features serde`, `-p instrid`, `-p engine`.
- A new example crate, `examples/binance` (`binance-example`, not published): spot trading on
  Binance through `engine::event_loop::run` (feed, account stream, executor, RMS checks, a
  journal, Telegram notices), with a step-by-step guide. CI tests it in a job of its own.

### `tradeprim`

- **Breaking:** `currency_notional` is gone (moved to `instrid` as `SettlementNotional`), with
  `ParseCurrencyNotionalError`, which nothing produced.
- **Breaking:** `CurrencyTag::new` is crate-private and `const`: a tag comes from a registry
  `Currency`, via `From` or the new `const fn Currency::tag()`.
- Added: `CurrencyTag::code() -> &str`.

### `instrid`

- **Breaking:** `Asset` is an enum, one variant per kind: `Currency(CurrencyTag)` (ISO 4217 only,
  with its precision), `Crypto`, `Equity`, `Commodity` (a name each) and `Other(OtherAsset)` (name
  + class, for `Index`, `FixedIncome`, `RealEstate`; private fields). One asset has one
  representation, so two spellings can't become two `HashMap` keys.
  - `Asset::new(name, class)` builds the variant of its class and returns
    `Result<Asset, AssetError>` (was `InlineStrError`): `Name` (too long, not ASCII),
    `UnknownCurrency` (class `Currency`, not an ISO code). It is no longer `const`.
  - `const` constructors for constants: `Asset::currency(Currency)`, `crypto`, `equity`,
    `commodity`, `other(name, class)` (`other` rejects classes with their own variant:
    `AssetError::HasOwnVariant`). `From<Currency> for Asset`.
  - `Asset::name()` returns `&str` (was `InlineStr<12>`).
  - Serde and `Display` are unchanged (`{"name":"USD","class":"Currency"}`, `Currency|USD`);
    deserializing checks a currency against the ISO registry.
  - A coin ticker that is also an active ISO code (SCR) becomes a currency through `Asset::new`;
    build it with `Asset::crypto`.
- **Breaking:** instruments settle in an `Asset`: `Stock`, `FuturesContract` and `OptionContract`
  take `settlement: Asset` (was `settlement_currency: Currency`); the getter and
  `TradedInstrument::settlement()` return `&Asset`. Pass `Currency::usd().into()`.
  - Serde: `"settlement_currency":"USD"` is now `"settlement":{"name":"USD","class":"Currency"}`,
    so stored instruments from 0.2 don't load.
  - `Display` is unchanged: `Stock:Equity|SPY/Currency|USD@ARCX(USD)`.
  - Smaller: `Stock` 46 bytes (was 56), `FuturesContract` 52 (64), `OptionContract` 64 (72),
    `Instrument` 64 (72).
- Added: `instruments::Crypto`, a spot pair (BTC/USDT, BTC/EUR, EUR/USDT), and
  `Instrument::Crypto` (exhaustive matches must handle it). `Crypto::new(base, quote, mic)` is
  `const` and returns `Err(NoCryptoAsset)` unless one side is an `Asset::Crypto`; deserializing
  checks it too. It settles in its quote. 32 bytes.
- Added: `Mic::xxxx()` / `MicIso::xxxx()`, ISO 10383 "no market", for venues without a MIC. Two
  such venues give the same `Instrument` for the same pair.
- **Breaking:** money is in the settlement asset: `settlement_notional::SettlementNotional
  { value, settlement: Asset }` replaces `tradeprim::currency_notional::CurrencyNotional`, with a
  `settlement()` getter. `SnAddError::SettlementMismatch(Asset, Asset)` replaces
  `CnAddError::CurrencyMismatch` (`Settlement mismatch: Currency|USD != Crypto|USDT`). `Display`
  is unchanged: `552_812.5 (USD)`.
- **Breaking:** `Specification::new` takes `tick_size_settlement: (Price, Asset)` (was
  `tick_size_currency: (Price, Currency)`). `Spec` has `tick_size_settlement()` and
  `settlement_notional()` (were `tick_size_currency()` and `currency_notional()`);
  `InvalidSpecification::PointValueNotRepresentable`'s field is `tick_size_settlement`.
- Added: `symbols::SymbolTable`, names and the instruments they stand for, both ways, built from
  the instruments a run uses. `insert` refuses a name that already stands for another instrument
  (`Collision`); an instrument's first name is the one `name` returns.
- `InlineStrError` is `Clone + Copy`.

### `mdata`

- **Breaking:** a candle says when it ends. New trait `HasEnd: HasTimestamp`, `end()`: the first
  moment after the record (09:30:00 for the one-minute candle of 09:29). `Candle` requires it.
  Whoever decodes a source sets it: adds the length to a source that gives only the open, a
  millisecond to one that gives the last millisecond (Binance's `09:29:59.999`). `Tagged<R>`
  passes it on.
- **Breaking:** `Ohlcv::new(start..end, open, high, low, close, volume)` and
  `Ohlcv::seed(start..end, first)` take the candle's span (were a start `Timestamp`).
- **Breaking:** `MarketData::Record` needs only `Debug + HasTimestamp` (was `HasLastPrice`). Code
  generic over a stream that reads prices adds the bound it needs.
- Added: `session::Session`, a market's trading hours, all given by the caller:
  `Session::new(tz, open, close, &[Weekday])` (a close at or before the open is on the next day),
  `with_break(start, end)`. It tells whether a moment is in (`contains`, `outside` →
  `Outside::{NoTrading, Closed, Break}`), which trading day it belongs to (`trade_date`: the day
  its session closes on, as CME counts), the span between breaks (`span`, `span_end`), and when a
  trading day opens and closes (`open_of`, `close_of`). It compares exact moments; local times a
  clock change makes ambiguous follow jiff's `compatible` rule. `SessionError` for a session with
  no length or a misplaced break.
- **Breaking:** `SessionAggregator::new(Session)` (was `new(start, end, tz)`). Records in a break
  or on a day that doesn't trade are left out too, and counted by `outside_session`.
  `SessionType`, `session_type`, `current_key` and `within_session` are gone: ask the `Session`.
- **Breaking:** `WeekAggregator::current_week_start` is gone.
- Changed: an aggregator's bar ends when it was meant to, not with its last record, so a record
  that ends with it is known to be its last: `CandleAggregator`'s an interval after its start, or
  at the next origin if that comes first; `SessionAggregator`'s at the close; `WeekAggregator`'s
  at the next Sunday's local midnight.
- Added: `stream::Kept`, the records of a stream whose time a closure keeps (errors pass), and
  `Counts`, how many it saw and kept, readable after the stream is gone.
- Added: `symbols::MdSymbols`, a market-data source's naming: the name to ask it for an instrument
  by, and the instrument a record's name stands for. `SymbolTable` implements it.
- **Breaking:** `formats` is gone (`formats::frd`, and `ChainReader` with the `frd-chain`
  feature): parsing a vendor's files is for whoever reads that vendor. `mdata` no longer depends
  on `futchain`.

### `oms`

- **Breaking:** new `RejectReason::OutOfTradingHours`: the venue takes no orders for the
  instrument now. Exhaustive matches must handle it. `RejectReason` is `Display`.
- **Breaking:** new `Request::StartTimer(Timer, Duration)`, and `protocol::Timer`:
  `Strategy(u32)` (numbered by the strategy) or `Backoff(Instrument)` (the OMS's). Starting a
  pending timer again replaces it.
- Added: `holding::Holding`, a position and its entry, the average price of the fills that built
  it. Adding to a position moves the entry to the average; reducing keeps it; going through flat
  starts a new one.
- **Breaking:** `Portfolio` holds a `Holding` per instrument: `holding(&Instrument)`,
  `holdings()` (replaces `positions()`), `set_holding(Instrument, Holding)` (what the venue says,
  whatever the fills add up to). `position()` returns a `Position` (was `&Position`).
- Changed: after a reject, the OMS sends no new order for that instrument for a while: 1 s
  (`BACKOFF_FIRST`), doubling with each reject in a row up to 60 s (`BACKOFF_MAX`). It asks for a
  `Timer::Backoff` at the next reconcile; `Oms::on_backoff_over` ends the wait. An ack or a fill
  starts the count again. The third reject in a row (`REJECTS_IN_A_ROW`) is an ERROR line,
  `3 rejects in a row, the last: <reason>`, once until an order goes through. Cancels are not
  held back.
- Added: `Oms::on_market_closed` and `on_market_open`: no new order for the instrument while its
  market is closed; cancels still go out, and what is still wanted goes out once it opens. Every
  market is open until said otherwise.
- Changed: the OMS's `reject` line carries `reason`. New lines: `no new order for <wait>`,
  `orders may go out again`, `market closed: no new orders`, `market open: orders may go out`.
- Added: `symbols::VenueSymbols`, a venue's naming and price units for its gateway: `type Name`
  (a symbol, or several fields), `name`, `instrument(&Self::Name)`, `price_from_venue`,
  `price_to_venue`. `SymbolTable` implements it with `Name = String` and prices as they are.
- Added: `OrderId` is `FromStr` and `Display` (the hyphenated UUID).

### `engine`

- **Breaking:** `Kind` has four new variants: `Timer(Timer)`, a timer that came due;
  `Held(Instrument, Holding)`, what the venue says we hold; `MarketClosed(Instrument)` and
  `MarketOpen(Instrument)`. Exhaustive matches must handle them.
- **Breaking:** `Executor<M>` is generic over the record it fills on (was generic methods over
  `M: Candle + HasInstrument`). The simulators implement it for any `M: Candle + HasInstrument`;
  `tests/quotes.rs` has one that fills on quotes. An executor never gets a `StartTimer`.
- **Breaking:** `Traded::on_event(&Event<R>, &Portfolio, &mut Timers)`. Its default hands each
  event to a handler with a default of its own: `on_market_data`, `on_fill`, `on_ack`,
  `on_reject`, `on_cancel_response`, `on_expired`, `on_feed_error`, `on_market_closed`,
  `on_market_open`, `on_timer` (panics: a strategy that starts timers writes it). It panics on a
  `Kind::Held`. New `Traded::done()`, `false` by default.
- Added: `strategy::Timers` (`start(key, after)`), the timers a strategy asks for during an
  event; `Switched`, a strategy that hears what the venue holds (`on_held`); `Live<S>`, which
  runs one and sends it `Kind::Held`.
- **Breaking:** `run` needs `Q::Record: HasEnd`. It stops once the strategy is done. What the
  venue holds goes to the portfolio as is, a market closing or opening goes to the OMS, the OMS's
  timers go to the OMS only, and the strategy's timers go to the queue.
- `SimQueue` keeps timers (`timers::Pending`): one comes due its duration after it was started,
  after the executor's events due at the same time, and none after the market data has ended.
- Added: `liveness`: `Liveness` works out whether a feed is current, behind, quiet or silent
  from what arrives and when; `OnFeed` says what to do in each case as an `Action` (`Trade`,
  `Simulate`, `Halt`, `Stop`), and `Defaults` keeps every default. `Limits::new` or `parse`
  (`"30s"`, `"1m 30s"`) set by whoever knows the feed; `LimitsError`.
- **Breaking:** log lines carry `md`, the span of the last market-data record the strategy got:
  `<time> md=<start>/<end>` in the diagnostics log, `"md":"<start>/<end>"` after `timestamp` in
  the execution log. `SimClock::set_md`, `md`. Anything that parses log lines must follow.
- Added: `SimClock::wall()`: lines stamped with the wall clock, for live runs (`new()` keeps the
  event's time, for backtests).
- Added: `telemetry::init_with(clock, dir, prefix, extra)`, with one more layer that sees every
  line whatever `RUST_LOG` says (one that sends errors somewhere, say).

### `lab`

- The Kafka candles carry their `schema` (`formats::Schema`: `ohlcv-1s` or `ohlcv-1m`; any
  other fails to parse) and end one candle length after they open.
- Gone: the FRD bins (`file_reader`, `file_reader_unsafe`), `untested`, and the FRD sample data.

### From 0.3.0-rc.3

What breaks for code written against the last release candidate:

- `VenueSymbols::instrument(&Self::Name)`, with the new associated type `Name`.
- `liveness::Limits`' fields are private: `Limits::new` or `parse`.
- `RejectReason::OutOfTradingHours`; `Kind::MarketClosed`, `Kind::MarketOpen`.
- `HasEnd`, required by `Candle`; `Ohlcv::new` and `seed` take `start..end`.
- `SessionAggregator::new(Session)`; `SessionType`, `session_type`, `current_key`,
  `within_session` and `WeekAggregator::current_week_start` are gone.
- `mdata::formats` and the `frd-chain` feature are gone.
- `Session` compares exact moments: on a day the clocks change, a time is in the session if
  it falls between that day's open and close, not if its local clock time does.
- `Executor<M>`; `MarketData` no longer needs `HasLastPrice`; `run` needs `Q::Record: HasEnd`.
- `SimClock::wall()`; log lines carry `md`, and a live run's times are the wall clock.
- The OMS's `reject` line carries `reason`.

## 0.2.0

The runtime moved out of `lab` into two new crates, `mdata` (market data) and `engine` (events,
the loop, simulators, logging), and into `oms` (order management). Time handling moved from
`chrono`/`chrono-tz` to `jiff` 1.0. Nothing is re-exported from the old places.

### Whole workspace

- **Breaking:** `chrono` and `chrono-tz` are replaced by `jiff` 1.0 in every public API:

  | 0.1 | 0.2 |
  |---|---|
  | `DateTime<Utc>` | `jiff::Timestamp` |
  | `NaiveDate`, `NaiveTime`, `NaiveDateTime` | `jiff::civil::{Date, Time, DateTime}` |
  | `TimeDelta` / `Duration` | `jiff::SignedDuration` |
  | `chrono::Weekday::Fri` | `jiff::civil::Weekday::Friday` |
  | `chrono_tz::America::Chicago` | `jiff::tz::TimeZone::get("America/Chicago")?` |

  `TimeZone::get` is fallible: it needs a tz database. With jiff's default features that is the
  system copy on Unix and a bundled copy on Windows.
- **Breaking:** times print the way jiff prints them, RFC 3339: `1970-01-01T00:01:00.2Z`, not
  `1970-01-01 00:01:00.200 UTC`. This includes log lines: anything that parses log times must
  follow.
- All crates are `0.2.0`. `cargo audit` runs in CI.

### `tradeprim`

- **Breaking:** one `decimal::ParseDecimalError` replaces `ParsePriceError`,
  `ParseQuantityError`, `ParseQuoteNotionalError` and `ParsePointValueError`.
- **Breaking:** parsing is strict: a leading `+`, whitespace anywhere, and forms like `1.+5` are
  errors.
- Added: `volume::Volume` (the decimal places of `Quantity`, stored as `u128` so sums can't
  overflow; `Add`, `Sum`, `FromStr`, `From<Quantity>`, `from_units` for whole units) and
  `decimal::{parse_decimal, Decimal}`.

### `instrid`

- **Breaking:** contract years end at `instruments::MAX_YEAR` (9999). `FuturesContract::new`,
  `OptionContract::new` and deserialisation reject later years.
- **Breaking:** `FuturesContract::with_year` and `with_year_tenor` return
  `Result<Self, InvalidContractDate>`.
- `Specification::new` accepts any positive tick, above 1.0 too (a tick of 5 index points, say).

### `futchain`

- **Breaking:** `EndOfTrading::calculate` returns `jiff::civil::Date`; the rules' weekdays are
  `jiff::civil::Weekday`.
- **Breaking:** new `FutChainError::YearPastMax`: `FutChain::new` rejects a contract past
  `MAX_YEAR`. Exhaustive matches must handle it. Stepping past December 9999 panics.

### `indicators`

- **Breaking:** modules are snake_case: `atr`, `ewma`, `rsi`, `sma`, `tr` (were `ATR`, `EWMA`,
  `RSI`, `SMA`, `TR`).
- Fixed: the README example.

### `mdata` (new)

- Record traits, moved from `lab` and renamed: `HasTimestamp` (was `Timestamped`),
  `HasInstrument` (`Instrumented`), `HasSymbol` (`Symboled`), `HasLastPrice` (`RelevantPrice`),
  `Candle`. Plus `MarketData` (a fallible record stream) and `Tagged<R>`.
- **Breaking:** `Candle` no longer has `volume()`. It is the new `HasVolume::volume() -> Volume`;
  code that reads volume adds the `HasVolume` bound.
- `Ohlcv`: a plain candle, with `seed` and `merge` for building longer candles.
- `aggregation`, moved from `lab`: `CandleAggregator::new(SignedDuration, Option<civil::Time>,
  TimeZone)`, `SessionAggregator::new(Time, Time, TimeZone)`, `WeekAggregator::new(TimeZone)`.
  They return `Ohlcv`; `lab::aggregation::Bar` is gone.
- `formats::frd`, moved from `lab`: `parse_line(&str) -> Result<Ohlcv, ParseError>`, `Field`,
  `EXCHANGE_TZ`. `FrdCandle` is gone (`Ohlcv::new` takes open, high, low, close; `FrdCandle::new`
  took high, low, open, close). `FrdCandleParsingError` → `ParseError`, `FrdField` → `Field`.
- `formats::frd::{ChainReader, ReadError}` (were `FrdFutChainMdReader`, `FrdMdError`) need the
  `frd-chain` feature, which pulls in `futchain`.

### `oms`

- **Breaking**, moved from `lab`: `manager::Oms`, `portfolio::Portfolio`,
  `rms::{Rms, NaiveRms, MaxPositionRms, HaltedRms}`, `desired::Desired`, and the executor
  protocol `protocol::{ExecEvent, Request, RejectReason, RequestSink}`.
- **Breaking:** `Oms::on_exec(&ExecEvent, &mut Portfolio)` replaces `on_event`. `reconcile` sends
  through any `RequestSink`.
- **Breaking:** `Fill`'s time is a `Timestamp`; `TimeInForce::GoodTillDate(civil::Date)`,
  `GoodTillDatetime(Timestamp)`.
- **Breaking:** order-lifecycle log lines have the target `oms::EXEC_TARGET` (`"exec"`).
- Added: `ExecEvent::order_id()`, `Oms::unacked()`, `Oms::working()`.
- Changed: `MaxPositionRms::approve_order` judges the position an order leads to, not the
  order's size. Under a cap of 1, long 1 → short 1 (a sell of 2) now goes through.
- Changed: `MaxPositionRms::clamp_position` logs nothing. The OMS's "send market order" line
  carries `want` (before the clamp) next to `dp` (after it).
- Changed: a refused cancel (`CancelResponse(id, false)`) is retried on the next reconcile while
  the order is still live and no longer wanted. It used to be never retried.

### `engine` (new)

- Moved from `lab`: `event::{Event, Kind, EventSource, Scheduled, Scheduler}`.
- **Breaking:** `Kind<R>` is `MarketData(R) | Exec(ExecEvent) | FeedError`: `Kind::Ack`, `Fill`,
  `Reject`, `CancelResponse` and `Expired` are now `Kind::Exec(ExecEvent::…)`. `EventSource`
  extends `RequestSink`, so a queue's `submit` lives in its `RequestSink` impl.
  `Event::into_kind()` takes the kind out of an event.
- `executor::Executor` and the simulators `sim::{SimQueue, MarketExecutor,
  MarketStopLimitExecutor}`. One generic `SimQueue<MD, E>` replaces the FRD and Kafka queues.
  `MarketStopLimitExecutor` ignores time in force and isn't ready for use. The simulators ignore
  a venue reject for an order they don't know, instead of panicking.
- `merge::{scheduled_first, NextRecord}`: how feed records and scheduled events interleave.
- `strategy::Traded` (what the loop needs of a strategy) and `event_loop::run`, the loop itself.
  `run` logs every feed error as a warning.
- **Breaking:** `telemetry::init(clock, dir, prefix)` replaces `init`, `init_json` and
  `LOG_JSON`: two files, rotated weekly, the execution log (JSON, `exec` target only) and the
  diagnostics log (the rest).
- `utils::dt_trigger::DateTimeTrigger::new(Timestamp, SignedDuration)`, `check_dt(Timestamp)`.
- Examples `market_order` and `simulated_stop`.

### `lab`

- What moved out isn't re-exported; import it from `mdata`, `engine` or `oms`.
- Left in `lab`: `strat_1`, the bins, the Kafka formats (`kafka` feature) and `untested`
  (`parse_frd_line_unchecked`, `parse_civil_frd_unchecked`, was `parse_naive_frd_unchecked`,
  and `OffsetCache`).
- `lab` turns on `tracing`'s `release_max_level_info`; `mdata`, `engine` and `oms` don't. A crate
  that stops depending on `lab` has to turn it on itself.
