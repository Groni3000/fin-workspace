# engine

The runtime around a strategy: events, the queue that orders them, and the
executors that turn requests into acks and fills. Built on
[`mdata`](../mdata) (market-data records) and [`oms`](../oms) (orders, fills, and the
order protocol: `ExecEvent`, `Request`, `RejectReason`, `RequestSink`).

| Module | What's in it |
|---|---|
| `event` | `Event`, `Kind` (market data, an executor's `ExecEvent`, a feed error, or a timer that came due), `EventSource`, and `Scheduled`/`Scheduler` for events due in the future |
| `event_loop` | `run`: the one loop that drives a `Traded` strategy through a queue (clock, OMS, strategy, reconcile, per event) |
| `executor` | the `Executor` trait: whatever fills, cancels and rejects orders. It says which records it fills on: the ones in `sim` take candles |
| `liveness` | `Liveness`: whether a feed is current, behind, quiet or silent, from what arrives and when; `OnFeed`, what to do in each case (trade, simulate, halt, stop), with defaults; `Limits`, set by whoever knows the feed |
| `merge` | the one rule for merging feed records with scheduled events: `scheduled_first` and `NextRecord` |
| `sim` | backtest-only pieces: `SimQueue`, `MarketExecutor`, `MarketStopLimitExecutor` |
| `strategy` | the `Traded` trait: what the event loop needs of a strategy (react to each event, say what it wants to hold, say when it's done), and `Timers`, the timers it asks for |
| `telemetry` | `SimClock`, which stamps log lines with the event's time (a backtest) or the wall clock (live) and the span of the last market data, and `init`, which logs to two weekly-rotated files: the execution log (order lifecycle, JSON) and the diagnostics log (everything else) |
| `timers` | `Pending`: the timers a queue keeps until they come due |
| `utils` | helpers for strategies, such as `dt_trigger::DateTimeTrigger` |

## The idea

Everything that happens is an `Event`: market data, an ack, a fill, a reject.
An `EventSource` hands them out in time order and, as a `RequestSink`, accepts
`Request`s (send an order, cancel one). The caller reacts to each event and submits requests;
it never knows whether a simulator or a venue is on the other side.

In a backtest that source is a `SimQueue`. It merges a market-data stream
with what a simulated executor schedules: a scheduled event wins a tie with
market data, and equal-time scheduled events go out in the order they were
scheduled. The executor sees every event before the caller does, so it can
fill against each record. Which records those are is up to the executor: the two
in `sim` fill on candles, and one written for quotes works in the same queue
(see [`tests/quotes.rs`](./tests/quotes.rs)).

## Examples

Each example is a folder under [`examples/`](./examples) with its own README:

| Example | What it shows |
|---|---|
| [`market_order`](./examples/market_order) | a complete backtest through the full pipeline: enter long, add, exit, go short, exit, with market orders. Backtests and replays only |
| [`simulated_stop`](./examples/simulated_stop) | a strategy that keeps its own stop and exits at market, instead of a stop order at the venue |

```bash
cargo run -p engine --example market_order
cargo run -p engine --example simulated_stop
```

Each example asserts its own output and is run by `cargo test`, so a behaviour
change breaks the build. The output shown in an example's README is not checked
automatically: keep it in sync with the `expected` list in its `main.rs`.
