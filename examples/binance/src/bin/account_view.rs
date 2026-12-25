//! The account, kept up to date in a terminal of its own:
//! `cargo run -p binance-example --bin account_view -- <profile>`.
//!
//! Balances and open orders come from REST, fetched again after each burst of user data stream
//! events, every minute, and on `r`. Below them, the stream's events since the start. `q` quits;
//! a feed that gives up is started again.

use std::collections::VecDeque;
use std::path::Path;
use std::process::ExitCode;
use std::sync::mpsc::RecvTimeoutError;
use std::time::{Duration, Instant};

use binance_example::account::{self, Balance, OpenOrder, Owner};
use binance_example::bridge::{self, Bridge};
use binance_example::instruments;
use binance_example::orders::{self, BoxError};
use binance_example::profile::Profile;
use binance_example::user_feed::{self, UserEvent, Watchdog};
use binance_example::user_stream::{Trade, Update};
use binance_sdk::spot::rest_api::RestApi;
use binance_sdk::spot::websocket_api::WebsocketApiHandle;
use instrid::instruments::Instrument;
use instrid::prelude::TradedInstrument;
use jiff::Timestamp;
use oms::protocol::ExecEvent;
use ratatui::crossterm::event::{self, Event, KeyCode, KeyEventKind, KeyModifiers};
use ratatui::layout::{Constraint, Layout, Rect};
use ratatui::style::{Color, Modifier, Style, Stylize};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Cell, List, Paragraph, Row, Table, TableState};
use ratatui::{DefaultTerminal, Frame};
use tokio::runtime::Runtime;
use tokio::sync::mpsc::UnboundedReceiver;
use tradeprim::Side;
use tradeprim::quantity::Quantity;

const PROFILES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/profiles.toml");

/// How often REST is asked when the stream is quiet.
const REFRESH: Duration = Duration::from_secs(60);
/// A trade brings a few events at once (`NEW`, `TRADE`, balances): one fetch for all of them.
const SETTLE: Duration = Duration::from_millis(300);
/// How long to wait for a key before looking at the feed again.
const TICK: Duration = Duration::from_millis(200);
/// The fewest rows the events get, borders included.
const MIN_EVENTS: u16 = 8;
/// How many of the stream's events are kept.
const HISTORY: usize = 100;

type Feed = Bridge<UserEvent, ()>;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), BoxError> {
    let name = std::env::args()
        .nth(1)
        .ok_or("usage: account_view <profile>")?;
    let profile = Profile::load(Path::new(PROFILES), &name)?;
    // Not `profile.rest()`: its retries resend the first signature, stale after 5 s.
    let client = orders::trading_client(&profile)?;
    let api = profile.env.ws_api(profile.ws_api_builder().build()?);
    let rest = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?;
    let mut view = View::new(format!("{name} ({:?})", profile.env));
    let feed = start(api.clone())?;

    let mut terminal = ratatui::init();
    let shown = show(&mut terminal, &mut view, feed, &api, &rest, &client);
    ratatui::restore();
    shown
}

/// Draws the account until `q`.
fn show(
    terminal: &mut DefaultTerminal,
    view: &mut View,
    mut feed: Feed,
    api: &WebsocketApiHandle,
    rest: &Runtime,
    client: &RestApi,
) -> Result<(), BoxError> {
    let mut fetch_at = Instant::now();
    loop {
        if Instant::now() >= fetch_at {
            view.fetched = Fetched::Fetching;
            terminal.draw(|frame| view.render(frame))?;
            view.refresh(rest, client);
            fetch_at = Instant::now() + REFRESH;
        }
        terminal.draw(|frame| view.render(frame))?;

        if event::poll(TICK)?
            && let Event::Key(key) = event::read()?
            && key.kind == KeyEventKind::Press
        {
            match key.code {
                KeyCode::Char('q') | KeyCode::Esc => break,
                KeyCode::Char('c') if key.modifiers.contains(KeyModifiers::CONTROL) => break,
                KeyCode::Char('r') => fetch_at = Instant::now(),
                KeyCode::Down | KeyCode::Char('j') => view.scroll = view.scroll.saturating_add(1),
                KeyCode::Up | KeyCode::Char('k') => view.scroll = view.scroll.saturating_sub(1),
                KeyCode::PageDown => view.scroll = view.scroll.saturating_add(10),
                KeyCode::PageUp => view.scroll = view.scroll.saturating_sub(10),
                _ => {}
            }
        }

        loop {
            match feed.recv_timeout(Duration::ZERO) {
                Ok(event) => {
                    view.see(event);
                    fetch_at = fetch_at.min(Instant::now() + SETTLE);
                }
                Err(RecvTimeoutError::Timeout) => break,
                Err(RecvTimeoutError::Disconnected) => {
                    feed.finish().map_err(|_| "the feed's thread panicked")?;
                    view.log(Kind::Stream, "starting the feed again".to_string());
                    feed = start(api.clone())?;
                    break;
                }
            }
        }
    }
    drop(feed);
    Ok(())
}

/// The user data feed on a thread of its own, until it gives up.
fn start(api: WebsocketApiHandle) -> std::io::Result<Feed> {
    bridge::spawn(move |events, _: UnboundedReceiver<()>| async move {
        let forever = std::future::pending();
        user_feed::run(&api, Watchdog::default(), &events, forever).await;
    })
}

enum Stream {
    Connecting,
    Subscribed(String),
    Reconnecting(String),
    Lost(String),
}

enum Fetched {
    Never,
    Fetching,
    At(String),
    Failed(String),
}

#[derive(Clone, Copy)]
enum Kind {
    Fill(Side),
    Accepted,
    Rejected,
    Expired,
    Foreign,
    Stream,
    Invalid,
}

struct Logged {
    at: String,
    kind: Kind,
    text: String,
}

struct View {
    title: String,
    stream: Stream,
    subscribed_before: bool,
    fetched: Fetched,
    balances: Vec<Balance>,
    open_orders: Vec<OpenOrder>,
    /// The first balance row shown.
    scroll: usize,
    /// Newest first.
    events: VecDeque<Logged>,
}

impl View {
    fn new(title: String) -> Self {
        Self {
            title,
            stream: Stream::Connecting,
            subscribed_before: false,
            fetched: Fetched::Never,
            balances: Vec::new(),
            open_orders: Vec::new(),
            scroll: 0,
            events: VecDeque::new(),
        }
    }

    /// Fetches balances and open orders. On failure the last ones stay.
    fn refresh(&mut self, rest: &Runtime, client: &RestApi) {
        let fetched = rest.block_on(async {
            Ok::<_, BoxError>((
                account::balances(client).await?,
                account::open_orders(client, instruments::symbols()).await?,
            ))
        });
        match fetched {
            Ok((mut balances, open_orders)) => {
                // The assets we trade first.
                balances.sort_by_key(|b| (!traded(&b.name), b.name.clone()));
                self.balances = balances;
                self.open_orders = open_orders;
                self.fetched = Fetched::At(now());
            }
            Err(e) => self.fetched = Fetched::Failed(format!("{} {e}", now())),
        }
    }

    fn see(&mut self, event: UserEvent) {
        match event {
            UserEvent::Subscribed => {
                self.stream = Stream::Subscribed(now());
                if self.subscribed_before {
                    let text = "subscribed again; whatever happened meanwhile is not shown";
                    self.log(Kind::Stream, text.to_string());
                }
                self.subscribed_before = true;
            }
            UserEvent::Update(update) => match update {
                Update::Exec {
                    event: ExecEvent::Ack(id),
                    ..
                } => self.log(Kind::Accepted, id.to_string()),
                Update::Exec {
                    event: ExecEvent::Reject(id, reason),
                    ..
                } => {
                    self.log(Kind::Rejected, format!("{id}: {reason:?}"));
                }
                Update::Exec {
                    event: ExecEvent::Expired(instrument, id),
                    ..
                } => {
                    self.log(Kind::Expired, format!("{id} on {}", symbol(instrument)));
                }
                Update::Exec { event: other, .. } => self.log(Kind::Invalid, format!("{other:?}")),
                Update::Fill { trade, .. } => self.log(Kind::Fill(trade.fill.side()), fill(&trade)),
                Update::Foreign { client_id } => {
                    self.log(
                        Kind::Foreign,
                        format!("an order changed, client id {client_id}"),
                    );
                }
                Update::Balances(_)
                | Update::Terminated
                | Update::ServerShutdown
                | Update::Other => {}
            },
            UserEvent::Invalid { raw, error } => self.log(Kind::Invalid, format!("{error}: {raw}")),
            UserEvent::Reconnecting { reason, after } => {
                let text = format!("reconnecting in {after:?}: {reason}");
                self.stream = Stream::Reconnecting(text.clone());
                self.log(Kind::Stream, text);
            }
            UserEvent::Down { blind } => {
                let text = format!("down: not subscribed for {} s", blind.as_secs());
                self.log(Kind::Stream, text);
            }
            UserEvent::Back { after } => {
                let text = format!("back after {} s", after.as_secs());
                self.log(Kind::Stream, text);
            }
            UserEvent::Lost { blind, reason } => {
                let text = format!("lost after {} s: {reason}", blind.as_secs());
                self.stream = Stream::Lost(text.clone());
                self.log(Kind::Stream, text);
            }
        }
    }

    fn log(&mut self, kind: Kind, text: String) {
        self.events.push_front(Logged {
            at: now(),
            kind,
            text,
        });
        self.events.truncate(HISTORY);
    }

    fn render(&mut self, frame: &mut Frame) {
        let orders_height = self.open_orders.len().max(1) as u16 + 3;
        // As tall as the balances need, leaving the events at least `MIN_EVENTS` rows.
        let room = frame
            .area()
            .height
            .saturating_sub(4 + orders_height + 1 + MIN_EVENTS);
        let balances_height = (self.balances.len() as u16 + 3).min(room);
        let [status, balances, orders, events, keys] = Layout::vertical([
            Constraint::Length(4),
            Constraint::Length(balances_height),
            Constraint::Length(orders_height),
            Constraint::Fill(1),
            Constraint::Length(1),
        ])
        .areas(frame.area());
        self.render_status(frame, status);
        self.render_balances(frame, balances);
        self.render_orders(frame, orders);
        self.render_events(frame, events);
        frame.render_widget(
            Line::from(" q quit · r fetch now · ↑↓ PgUp PgDn scroll balances").dark_gray(),
            keys,
        );
    }

    fn render_status(&self, frame: &mut Frame, area: Rect) {
        let stream = match &self.stream {
            Stream::Connecting => Span::from("● connecting").yellow(),
            Stream::Subscribed(at) => Span::from(format!("● subscribed at {at}")).green(),
            Stream::Reconnecting(why) => Span::from(format!("● {why}")).yellow(),
            Stream::Lost(why) => Span::from(format!("● {why}")).red(),
        };
        let fetched = match &self.fetched {
            Fetched::Never => Span::from("not yet").dark_gray(),
            Fetched::Fetching => Span::from("fetching…").yellow(),
            Fetched::At(at) => Span::from(format!("at {at}")).green(),
            Fetched::Failed(e) => Span::from(format!("failed at {e}")).red(),
        };
        let lines = vec![
            Line::from(vec![Span::from("stream  ").dark_gray(), stream]),
            Line::from(vec![Span::from("REST    ").dark_gray(), fetched]),
        ];
        let block = Block::bordered().title(format!(" Binance account · {} ", self.title).bold());
        frame.render_widget(Paragraph::new(lines).block(block), area);
    }

    fn render_balances(&mut self, frame: &mut Frame, area: Rect) {
        let shown = area.height.saturating_sub(3) as usize;
        self.scroll = self
            .scroll
            .min(self.balances.len().saturating_sub(shown.max(1)));
        let rows = self.balances.iter().map(|b| {
            let class = b
                .asset
                .map_or("name only".to_string(), |a| a.class().to_string());
            let locked = if b.locked == Quantity::ZERO {
                String::new()
            } else {
                b.locked.to_string()
            };
            let style = if traded(&b.name) {
                Style::new().add_modifier(Modifier::BOLD)
            } else if b.asset.is_none() {
                Style::new().dark_gray()
            } else {
                Style::new()
            };
            Row::new([
                Cell::from(b.name.clone()),
                Cell::from(class).dark_gray(),
                Cell::from(Line::from(b.free.to_string()).right_aligned()),
                Cell::from(Line::from(locked).right_aligned()).yellow(),
            ])
            .style(style)
        });
        let title = if self.balances.len() > shown {
            format!(
                " balances {}–{} of {} ",
                self.scroll + 1,
                (self.scroll + shown).min(self.balances.len()),
                self.balances.len()
            )
        } else {
            format!(" balances ({}) ", self.balances.len())
        };
        let table = Table::new(
            rows,
            [
                Constraint::Length(14),
                Constraint::Length(12),
                Constraint::Length(22),
                Constraint::Length(22),
            ],
        )
        .header(header(["asset", "class", "free", "locked"], 2))
        .block(Block::bordered().title(title));
        let mut state = TableState::default().with_offset(self.scroll);
        frame.render_stateful_widget(table, area, &mut state);
    }

    fn render_orders(&self, frame: &mut Frame, area: Rect) {
        let block = Block::bordered().title(format!(" open orders ({}) ", self.open_orders.len()));
        if self.open_orders.is_empty() {
            frame.render_widget(Paragraph::new(" none".dark_gray()).block(block), area);
            return;
        }
        let rows = self.open_orders.iter().map(|o| {
            let price = o.price.map_or("—".to_string(), |p| p.to_string());
            let owner = match &o.owner {
                Owner::Us(id) => Span::from(format!("ours {id}")).cyan(),
                Owner::Foreign(client_id) => Span::from(format!("not ours {client_id}")).magenta(),
            };
            Row::new([
                Cell::from(o.symbol.clone()),
                Cell::from(side(o.side)),
                Cell::from(o.kind.clone()),
                Cell::from(Line::from(format!("{} / {}", o.filled, o.quantity)).right_aligned()),
                Cell::from(Line::from(price).right_aligned()),
                Cell::from(o.status.clone()),
                Cell::from(owner),
            ])
        });
        let table = Table::new(
            rows,
            [
                Constraint::Length(10),
                Constraint::Length(5),
                Constraint::Length(16),
                Constraint::Length(24),
                Constraint::Length(16),
                Constraint::Length(17),
                Constraint::Fill(1),
            ],
        )
        .header(header(
            [
                "symbol",
                "side",
                "type",
                "filled / qty",
                "price",
                "status",
                "owner",
            ],
            3,
        ))
        .block(block);
        frame.render_widget(table, area);
    }

    fn render_events(&self, frame: &mut Frame, area: Rect) {
        let lines = self.events.iter().map(|e| {
            let (label, color) = match e.kind {
                Kind::Fill(Side::Buy) => ("fill", Color::Green),
                Kind::Fill(Side::Sell) => ("fill", Color::Red),
                Kind::Accepted => ("accepted", Color::Cyan),
                Kind::Rejected => ("rejected", Color::Red),
                Kind::Expired => ("expired", Color::Yellow),
                Kind::Foreign => ("not ours", Color::Magenta),
                Kind::Stream => ("stream", Color::Yellow),
                Kind::Invalid => ("invalid", Color::Red),
            };
            Line::from(vec![
                Span::from(format!("{} ", e.at)).dark_gray(),
                Span::from(format!("{label:<9}")).fg(color).bold(),
                Span::from(e.text.clone()),
            ])
        });
        let block = Block::bordered().title(" stream events, newest first ");
        frame.render_widget(List::new(lines).block(block), area);
    }
}

/// A bold header row; the columns from `right` on are right-aligned.
fn header<const N: usize>(names: [&'static str; N], right: usize) -> Row<'static> {
    Row::new(names.into_iter().enumerate().map(|(i, name)| {
        let line = Line::from(name);
        Cell::from(if i >= right && i < right + 2 {
            line.right_aligned()
        } else {
            line
        })
    }))
    .bold()
    .underlined()
}

fn side(side: Side) -> Span<'static> {
    match side {
        Side::Buy => Span::from("buy").green(),
        Side::Sell => Span::from("sell").red(),
    }
}

fn fill(trade: &Trade) -> String {
    let f = &trade.fill;
    format!(
        "{} {} {} @ {} · fee {} {} · trade #{} · order {}",
        symbol(f.instrument()),
        match f.side() {
            Side::Buy => "buy",
            Side::Sell => "sell",
        },
        f.quantity().qty(),
        f.price(),
        trade.fee.amount,
        trade.fee.asset,
        trade.id,
        f.order_id()
    )
}

/// Binance's symbol for a listed instrument.
fn symbol(instrument: Instrument) -> &'static str {
    instruments::all()
        .into_iter()
        .find(|l| l.instrument == instrument)
        .map_or("?", |l| l.symbol)
}

/// Whether one of the listed instruments has this asset.
fn traded(name: &str) -> bool {
    instruments::all().iter().any(|l| {
        l.instrument.base().name() == name || l.instrument.price_quotation().name() == name
    })
}

fn now() -> String {
    Timestamp::now().strftime("%H:%M:%S").to_string()
}
