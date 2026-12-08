# Step 3: the state

```sh
cargo run -q -p binance-example --bin cycle_step_3 -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

```text
...
01:46:06.000  candle 60731.95, held 0, want 0
...
01:46:11.000  timer Strategy(0), held 0, want 0
...
01:46:16.000  timer Strategy(0), held 0, want 0
...
01:46:36.000  timer Strategy(0), held 0, want 0
...
done: held 0, 0 orders unacked, 0 working
```

A timer every 5 s from the first candle: 6 phases for 3 cycles, then no more.

## Files

- `state.rs` (new): **what the strategy keeps track of as it runs.** Unlike the config, the
  state changes with the events: here, whether the first phase has begun, and how many phases
  are over. What's held is not in it: the portfolio knows that, and the strategy gets it with
  every event.
- `strategy.rs`: **the state at work.** The strategy keeps a `State`, fresh at the start. In
  `on_event`, the new lines:
  - wait for the first candle: the first phase begins with the market, not with whatever
    event comes first;
  - count a phase as over when the timer `PHASE_OVER` fires;
  - ask for that timer again, `phase` from now, until all `2 × cycles` phases are over.

  Changed line: `on_event` names the event and the timers it now uses (`_` in step 2).
- `main.rs`: one new line, `mod state;`.
- `config.rs`: as in step 1.

It still wants 0 all along: next, the position it wants in each phase.
