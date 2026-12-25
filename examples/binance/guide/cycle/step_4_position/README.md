# Step 4: the position it wants

```sh
cargo run -q -p binance-example --bin cycle_step_4 -- \
    backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

```text
01:46:06.000  candle 60731.95, held 0, want 0.0002
01:46:06.150  ack
01:46:07.000  candle 60731.96, held 0, want 0.0002
01:46:07.150  fill Buy 0.0002 @ 60731.96, held 0.0002
...
01:46:11.000  timer Strategy(0), held 0.0002, want 0
01:46:11.000  candle 60745.67, held 0.0002, want 0
01:46:11.150  ack
01:46:12.000  candle 60748.25, held 0.0002, want 0
01:46:12.150  fill Sell 0.0002 @ 60748.25, held 0
...
01:46:36.000  timer Strategy(0), held 0, want 0
...
01:51:03.000  candle 60808.13, held 0, want 0
done: held 0, 0 orders unacked, 0 working
6 fills, result before fees: 0.00508
```

## Files

- `strategy.rs`: **wanting a position.** The new lines want the quantity in phases 0, 2,
  4, …, and keep wanting 0 in the others and once all phases are over. That's all the strategy
  says: the OMS sees the gap between what's wanted and what's held, and sends the order that
  closes it.

  In the simulator, a market order is acknowledged 150 ms after it's sent, and fills at the
  next candle's open, which the strategy hears 150 ms after that candle.
- `main.rs`: the new lines print how many fills there were and what the sells brought in less
  what the buys cost, before fees.
- `config.rs`, `state.rs`: as in step 3.

After the last cycle it keeps going until the recording ends, wanting 0: next, it says when
it's done.
