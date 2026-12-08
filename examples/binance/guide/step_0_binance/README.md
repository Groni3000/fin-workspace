# Step 0: Binance

What every strategy on Binance stands on, built once. A strategy never sees any of it: it gets
candles and what happened to its orders, and says what position it wants. This step has no
program of its own: it is the library in `examples/binance/src/`, and the bins that try it.

## Try it

Copy `examples/binance/profiles.example.toml` to `profiles.toml` and fill in a profile (`demo`
needs a key made on Binance's demo site). Then:

```sh
# Binance answers, its clock is close to ours, and it lists the instruments we trade.
cargo run -q -p binance-example --bin ping -- demo
# The keys work: the account's balances, fees, and whether a run would start.
cargo run -q -p binance-example --bin account -- demo
# Binance's 1-second candles, as they come. Ctrl-C to stop.
cargo run -q -p binance-example --bin feed -- demo BTCUSDT
# The same, written to examples/binance/recordings/, for the backtests of the steps after.
cargo run -q -p binance-example --bin record -- demo BTCUSDT 300
```

The steps after run on `examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv`,
five minutes recorded on demo: no keys needed for those.

## What's in it

| file | what for |
|---|---|
| `profile.rs` | which Binance (live, testnet, demo) and the keys for it, from `profiles.toml` |
| `instruments.rs` | the symbols we trade, and Binance's filters on their prices and quantities |
| `kline.rs`, `gap.rs` | Binance's candle messages into ours; missed and repeated candles |
| `feed.rs` | candles from Binance, kept connected |
| `user_stream.rs`, `user_feed.rs` | what happens to our orders and balances, kept subscribed |
| `executor.rs` | our orders sent to Binance, and its answers into the engine's events |
| `rms.rs` | Binance's rules checked before an order goes: minimum value, fees paid in BNB, halts |
| `journal.rs` | what a run sent and holds, kept in a file across restarts |
| `live.rs` | all of the above as one source of events for the engine; orders to a simulator while candles are late |
| `backtest.rs` | a recording as the same events, orders filled by a simulator |
| `startup.rs` | what a bin does before its strategy starts: profile, logs, journal, checks |
| `notify.rs` | error lines to a Telegram chat |
