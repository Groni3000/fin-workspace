# Step 5: the end

```sh
cargo run -q -p binance-example --bin cycle_step_5 -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

```text
...
01:46:32.150  fill Sell 0.0002 @ 60754.91, held 0
...
01:46:36.000  timer Strategy(0), held 0, want 0
done: held 0, 0 orders unacked, 0 working
6 fills, result before fees: 0.00508
```

The run ends with the last phase, not with the recording: on Binance, there's no end of the
recording to stop at.

## Files

- `state.rs`: the new field `done`: the last cycle is over and nothing is held.
- `strategy.rs`: the new lines set `done` after each event, from the phases and from what the
  portfolio holds, and say it in `Traded::done`. The engine asks after each event, and stops
  once it's `true`. Done needs nothing held too: a sell still on its way when the last phase
  ends keeps the run going until its fill.

  Changed line: `on_event` names the portfolio, `pf`, which it now reads (`_` until now).
- `main.rs`, `config.rs`: as in step 4.

The strategy is complete. Next, the same program on Binance.
