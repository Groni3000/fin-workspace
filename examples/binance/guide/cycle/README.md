# `cycle`, step by step

A strategy that wants a quantity for 5 s, then nothing for 5 s, a few times over, and stops once
flat. It doesn't look at prices: it's there to show the whole way from an idea to orders on
Binance.

Every step runs over the demo recording in `examples/binance/tests/fixtures/`:

```sh
cargo run -q -p binance-example --bin cycle_step_<n> -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

| step | adds | what it is |
|---|---|---|
| [1](step_1_config/README.md) | `config.rs`, `main.rs` | the parameters of a run, fixed while it runs; `main` makes them from the arguments |
| [2](step_2_strategy/README.md) | `strategy.rs` | a strategy that only watches; `main` runs it over the recording |
| [3](step_3_state/README.md) | `state.rs` | what the strategy keeps track of as it runs: here, which phase it's in |
| [4](step_4_position/README.md) | lines in `strategy.rs`, `main.rs` | the position it wants in each phase: orders, filled by the simulator |
| [5](step_5_done/README.md) | lines in `strategy.rs`, `state.rs` | the end: done once flat after the last cycle |
| [6](step_6_binance/README.md) | lines in `main.rs` | on Binance: demo, testnet or live |
