# Kafka-like: replay, then live

A strategy that starts on a log of market data, as it would on a Kafka topic: it reads the log
from the beginning, in the simulator, and trades on Binance once it has caught up with the
present. The log is a plain file: the one the `record` bin writes, line by line, as candles come.

Here the strategy is [`cycle`](../src/strategies/cycle/README.md): it wants `quantity` for 5 s,
then nothing for 5 s, `cycles` times, and stops once flat.

## Running it

```sh
# Terminal 1: write Binance's 1-second candles to a file, until Ctrl-C.
cargo run -q -p binance-example --bin record -- demo BTCUSDT
# → examples/binance/recordings/demo-BTCUSDT-kline_1s-<start>.tsv

# Terminal 2, a minute or two later: follow that file.
cargo run -q -p binance-example --bin kafka_like -- \
    examples/binance/recordings/demo-BTCUSDT-kline_1s-<start>.tsv 0.0002 30
```

The profile and the symbol come from the file's name, so the orders go where the candles came
from. A cycle takes about 10 s of candles, so a recording 2 minutes long has about 12 of them
done in the simulator before anything goes to Binance: ask for more cycles than that.

## What happens

Started at 12:02:00 on a file whose first candle is from 12:00:00:

| time | what | orders go |
|---|---|---|
| 12:02:00.00 | the 120 candles in the file are read at once; each closed 2 s to 2 min ago: behind | to the simulator, as in a backtest |
| 12:02:00.05 | the end of the file: wait for the next line | – |
| 12:02:01.30 | `record` writes a candle that closed 0.3 s ago: current | to Binance, from now on |

The file is read faster than the strategy goes through it, so a current candle can be read
while older ones still wait for the strategy: orders go to Binance only once the strategy has
had every candle before it, and the simulator owes nothing for the orders it took.

At the switch, the strategy is first told what Binance really holds (what the simulator left
doesn't count), and the OMS closes whatever gap that leaves. From then on, each line `record`
writes is handed out as it comes.

Reaching the end of the file is not what switches: a candle's age is, taken when it's read. Had
`record` been behind itself, the end of the file would still be behind, and orders would stay
in the simulator.

The same rules as on Binance's own stream then hold (see the `cycle` README):

- a candle more than 10 s old once current: back to the simulator;
- nothing in the file for 30 s, not even Binance's ping (written every 20 s): halted, every
  order refused, and those in flight looked up on Binance; the next line ends it;
- still nothing 10 minutes into the halt: the run ends with an error.

Stopping `record` is the way to see the halt. Started again, `record` writes a new file: this
run keeps waiting on the old one, and ends after the 10 minutes.

## How it's built

Nothing here is particular to this strategy: the live queue takes its candles from a
`Market::Recording(path)` instead of `Market::Binance { .. }` (`src/live.rs`), and
`src/follow.rs` reads the file. Orders and fills go to and come from Binance as in any live run.
The journal is `examples/binance/journal/<profile>-kafka_like.json`; the logs are
`kafka_like-<profile>` in `examples/binance/logs/`.
