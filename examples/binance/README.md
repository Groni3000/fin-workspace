# binance-example

Copy `profiles.example.toml` to `profiles.toml`, fill it in, and check a profile with
`cargo run -p binance-example --bin ping -- testnet`.

## Layers

```text
                ╭──────────────────────────────────────────────────────╮
                │  engine::event_loop::run                             │
                │  strategy · OMS (unacked, working) · portfolio       │
                ╰──────────────┬───────────────────────────▲───────────╯
                       Request │                           │ Event: candle, ExecEvent
                ╭──────────────▼───────────────────────────┴───────────╮
                │  LiveQueue   RequestSink + EventSource               │
  main thread   │              merges candles and order events,        │
  synchronous   │              the clock never goes back               │
                ├──────────────────────────────────────────────────────┤
                │  Executor    our orders ⇄ Binance's terms            │
                │              no I/O: tested offline on recordings    │
                ╰──────────────┬───────────────────────────▲───────────╯
                       ToVenue │                           │ Reply, UserEvent, FeedEvent
                ╭──────────────▼───────────────────────────┴───────────╮
                │  bridge      a thread and two channels;              │
                │              knows nothing about orders              │
                ├──────────────────────────────────────────────────────┤
  bridge thread │  serve       REST: place an order, look one up       │
  tokio         │  user_feed   WebSocket API: the account's events     │
                │  feed        WebSocket streams: candles              │
                │  follow      or candles from a recording file        │
                ╰──────────────┬───────────────────────────▲───────────╯
                               ▼                           │
                ╭──────────────────────────────────────────────────────╮
                │                       Binance                        │
                ╰──────────────────────────────────────────────────────╯
```

The executor can't see the OMS: `run` owns it, and the queue only gets requests and hands out
events. What the executor keeps is what the OMS doesn't know:

| Kept by the executor               | What for                                                                  |
|------------------------------------|---------------------------------------------------------------------------|
| subscribed, and how many times     | refusing orders while the stream is down; looking orders up after it is back |
| trade ids seen                     | a trade can come twice, from the stream and from a lookup                 |
| the orders this run sent           | the stream reports every order of the account: another tool's trades must not move our position |
| for each: symbol, the REST answer, the subscription it was sent in | what to look up after a reconnect, and how             |
| orders rejected as never placed (no answer, not found for 30 s) | Binance trading one later panics; looked up after each reconnect too |

- The queue also keeps what the RMS needs and the portfolio doesn't hold: each instrument's last
  price and the free BNB (`rms::Observed`).
- The main thread runs the same `run` loop as a backtest. `submit` only puts the request in a
  channel; the OMS never waits on the network.
- The bridge thread runs everything that talks to Binance: both feeds and the executor's REST
  calls.
- The cost of one thread: a task that computes for long without waiting (parsing the 18 MB
  exchange info, say) holds up the others meanwhile.
- Unbounded channels: a main thread that falls behind is caught by measuring lag instead.

## Fees

Live runs trade with BNB fees only. Our position counts each fill's full quantity, and without
BNB, Binance takes a buy's fee out of what it buys.

- A run doesn't start where a fee is charged and not paid in BNB, or with less free BNB than the
  minimum (`rms::bnb_minimum`).
- Buys stop while free BNB is below the minimum; sells go on (`rms::BinanceRms`).
- BNB itself is never traded by `BinanceRms`: its fee is paid in BNB, so a fill doesn't move
  the balance by its quantity. Buy it by hand (`market_order`).
- A fee paid in anything else is logged.
