# Building a strategy, step by step

Each step is a complete program you can run, one folder each. A step adds a file, or lines to
a file of the step before. New lines in an old file are marked:

```rust
// ---------------------------------
// New lines
// ---------------------------------
code...
// --------------------------------
// END
// --------------------------------
```

Only the step's own new lines are marked; everything else is the step before, unchanged.

- [Step 0: Binance](step_0_binance/README.md). Built once for a venue, used by every strategy:
  connecting, candles, orders, the rules Binance sets.
- [`cycle`](cycle/README.md): a strategy that buys, waits, sells, a few times over. Steps 1 to 6,
  from its config to trading on Binance.

After the steps: [`kafka_like`](../kafka_like/README.md) runs the same strategy over market data
recorded earlier, then on Binance once it has caught up.
