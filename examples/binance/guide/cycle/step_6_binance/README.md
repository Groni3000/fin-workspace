# Step 6: on Binance

```sh
cargo run -q -p binance-example --bin cycle_step_6 -- demo BTCUSDT 0.0002 2
```

```text
notifications: Telegram
BTCUSDT on demo (Demo); logs in .../examples/binance/logs
held at the start: 0
fees paid in BNB: 0.02701262 free, buys stop below 0.01
00:00:00.000  Binance says held 0, want 0
14:52:21.000  candle 46924.59, held 0, want 0.0002
14:52:22.000  candle 46923.69, held 0, want 0.0002
14:52:23.018  ack
14:52:23.018  fill Buy 0.0002 @ 46929.03, held 0.0002
14:52:27.178  timer Strategy(0), held 0.0002, want 0
...
14:52:37.323  fill Sell 0.0002 @ 46913.63, held 0
14:52:42.179  timer Strategy(0), held 0, want 0
done: held 0, 0 orders unacked, 0 working
```

The strategy is the one of step 5, unchanged: only `main.rs` has new lines. The backtest arm
gives what it gave in step 5.

## Files

- `main.rs`: **the same strategy, on Binance.** A new arm in the `match`: the first argument
  names a profile in `profiles.toml` (`demo`, `testnet` or `live`), then come the symbol, the
  quantity and the cycles. The new functions:
  - `trade` does what Binance needs before the strategy starts (`startup::startup`: the
    profile and its keys, the logs, notifications, the journal of what the last run left, the
    symbol's filters, the fees), makes the config as the backtest does, and runs the strategy
    on the live queue instead of a recording. Orders go to Binance; what happens to them comes
    back as events, as in the simulator.
  - `on_binance` sends the error that stops a run to the notifications too, and waits for them
    to go out.

  Changed line: the usage's backtest line ends with a comma, as the usage has a second line now.
- `config.rs`, `state.rs`, `strategy.rs`: as in step 5.

## Live

The same arm, with the `live` profile: real money. What's different is outside the code:

- the key: one without withdrawals, for Spot only; its private key encrypted, the passphrase
  given for one command only, never kept in a file (see `profiles.example.toml`);
- a small quantity first: Binance takes nothing under 5 USDT an order;
- Ctrl-C stops a run wherever it is: what it holds stays held, and the journal
  (`examples/binance/journal/<profile>-cycle.json`) makes the next start hold it too.

Next: [`kafka_like`](../../../kafka_like/README.md), the same strategy over market data recorded
before, then on Binance once it has caught up.
