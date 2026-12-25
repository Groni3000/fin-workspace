# Step 1: the config

```sh
cargo run -q -p binance-example --bin cycle_step_1 -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

```text
BTCUSDT from examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv: 241 candles with trades
config:
  instrument  Crypto:Crypto|BTC/Crypto|USDT@XXXX
  quantity    0.0002
  cycles      3
  phase       5s
```

## Files

- `config.rs`: **what a run is set up with.** The parameters you'd tweak between runs: which
  instrument, how much, how many times, how long. Nothing changes them while the strategy runs,
  so the strategy can read them anywhere without asking whether they're still the same.
- `main.rs`: **setting up a run.** Reads the arguments and makes the config from them: the
  instrument from the recording's candles, the quantity checked against Binance's filters for
  it (as `instruments.rs` has them), 3 cycles unless told otherwise. The `match` on the first
  argument has one arm for now, `backtest`; Binance comes in step 6.

Nothing runs yet: the next step adds a strategy for `main` to run.
