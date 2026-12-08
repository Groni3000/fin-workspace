# Step 2: a strategy that only watches

```sh
cargo run -q -p binance-example --bin cycle_step_2 -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

```text
BTCUSDT from examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv: 241 candles with trades
config:
  ...
01:46:06.000  candle 60731.95, held 0, want 0
01:46:07.000  candle 60731.96, held 0, want 0
...
01:51:03.000  candle 60808.13, held 0, want 0
done: held 0, 0 orders unacked, 0 working
```

## Files

- `strategy.rs` (new): **what the strategy does as each event comes.** A strategy is a type
  that implements the engine's `Traded`:
  - `on_event` gets every event: a candle, an answer to an order, a timer it asked for. With
    it, the portfolio (what's held) and the timers (to ask for one). Here it ignores all three
    and wants a position of 0 in its instrument, whatever comes.
  - `desired` says the position it wants. The strategy never sends an order: the OMS compares
    what's wanted with what's held and sends the orders that close the gap. Here there is never
    a gap.

  It keeps the config to read its parameters from; this step uses only the instrument.
- `main.rs`: **running it.** The new lines make the strategy from the config and play the
  recording through it, in the simulator (`backtest::run`). `Printed` wraps the strategy and
  prints each event it gets, with what's held and what's wanted after it.
- `config.rs`: as in step 1.

Next, the strategy starts keeping track of something: the state.
