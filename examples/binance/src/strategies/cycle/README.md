# `cycle`: an example strategy

This is a showcase, not a strategy to make money with. It reads no prices and has no edge.
It exists to show two things:

- the whole pipeline on a real venue: the strategy, the OMS, the RMS, the executor, Binance and back;
- the recommended layout for a strategy.

## What it does

```
buy QTY → 5 s pass → sell QTY → 5 s pass
```

That's one cycle. It repeats `cycles` times (3 by default), then the run ends.

- `QTY` is `quantity`; 5 s is `phase`, which the bin sets to 5 s. Each phase ends on a timer.
- The first phase begins with the first candle: in the bin, the first with trades.
- All orders are market orders, so you see each one sent, acked and filled.

## Layout

```
examples/binance/src/strategies/cycle/
├── mod.rs        declarations and re-exports only
├── config.rs     Config: what can be tweaked, fixed for the whole run
├── state.rs      State: what the strategy tracks and changes while it runs
└── strategy.rs   Cycle: the logic
```

Each file answers one question:

- **`config.rs`: what can I set?** Every setting in one place, read once at the start and never
  changed.
- **`state.rs`: what does it remember?** Only what the strategy itself knows. The position held
  is the portfolio's, and orders are the OMS's: copies of them here would drift from the real
  thing.
- **`strategy.rs`: what does it do?** An event comes in, the state changes, and the wanted
  position follows from the config and the state.
- **`mod.rs`** only says what's inside, so the logic is never hidden behind a file name that says
  nothing.

A new strategy starts with the same four files. More can be added as it grows; these four stay.

The strategy lives in the library, not in the bin, so tests can import it and a backtest can run
it as well as a live run.

## Running it

The last step of the guide, `examples/binance/guide/cycle/step_6_binance/main.rs`, wires it
up: arguments, startup checks, the queue, and a printout of every event. It has two modes; both
run the same `Cycle`. The guide builds the strategy file by file, from step 1.

### Backtest

```sh
cargo run -p binance-example --bin cycle_step_6 -- backtest examples/binance/tests/fixtures/demo-BTCUSDT-kline_1s-1795657565.tsv 0.0002
```

Arguments: a recording of the market data stream, quantity, and cycles (3 if left out). The
`record` bin writes recordings; this one is about 5 minutes from demo. The run starts flat, in
the simulator: a market order fills at the next candle's open, and each answer from the "venue"
takes 150 ms. It ends with the result before fees:

```
done: held 0, 0 orders unacked, 0 working
6 fills, result before fees: 0.00508
```

Nothing checks what Binance would: a quantity it would refuse fills here.

### Live

```sh
cargo run -p binance-example --bin cycle_step_6 -- testnet BTCUSDT 0.0002
cargo run -p binance-example --bin cycle_step_6 -- demo BTCUSDT 0.0002 2
```

Arguments: profile (`demo`, `testnet` or `live`), symbol, quantity, and cycles (3 if left out). A
phase is 5 s.
Ctrl-C stops it wherever it is, and whatever it holds then stays held.

If the profile has a `telegram` table (see `profiles.example.toml`), every error line goes to
that chat, under `cycle-<profile>`, and so does the error or panic that stops the run, or the
`done: …` line of a run that finishes. So does the stream that follows our orders being down
for 30 s, and its coming back. Lines that come together go in one message,
one a second at most. Without the table nothing is sent, and the start says
`notifications: off`.

Orders go to Binance only while candles are current: one that comes more than 2 s after it
closed means the run is behind, and orders go to a simulator, as in a backtest, until candles
are current again (then from what Binance really holds). Nothing from market data for 30 s
halts the run: every order is refused, and the orders in flight are looked up on Binance. The
next candle ends the halt, or Binance's ping (it comes about every 20 s). Still nothing
10 minutes in, or a lookup that fails while halted, and the run ends with an error. So does
the stream that follows our orders being gone for 10 minutes. Each of these changes goes to the `telegram` chat.

## Stopping and starting again

Every order and fill goes into a journal, `examples/binance/journal/<profile>-cycle.json`
(not in git). At the next start, orders the last run never heard the end of are looked up on
Binance, and the run starts holding what the journal says. Only one run per profile at a time:
a second one is refused.

What the strategy itself counted is not kept: a restart begins with the first phase of the first
cycle again. Started holding, it holds for 5 s and sells; started flat, it buys at once.
Then it runs all its cycles.

## Tests

`the_cycle_strategy_over_the_demo_recording` in `examples/binance/tests/backtest.rs` runs the
backtest above and pins every fill and the result.

`the_cycle_strategy` in `examples/binance/tests/pipeline.rs` runs the real strategy through the
whole pipeline on a recording from Binance's demo environment, with phases of half a second, and
pins every line of the trace. A time from the wall clock, as a timer's, differs on every run, so
it shows as `(wall clock)`.
