use std::{
    error::Error,
    ops::Range,
    path::Path,
    sync::{
        Arc,
        atomic::{AtomicI64, Ordering},
    },
};

mod weekly;

use jiff::Timestamp;
use oms::EXEC_TARGET;
use tracing::Subscriber;
use tracing_subscriber::{
    EnvFilter, Layer, Registry,
    filter::filter_fn,
    fmt::{
        self, FmtContext, FormatEvent, FormatFields, MakeWriter,
        format::{JsonFields, Writer},
        time::FormatTime,
    },
    layer::{Identity, SubscriberExt},
    registry::LookupSpan,
    util::SubscriberInitExt,
};
use weekly::WeeklyFile;

/// What log lines are stamped with: a time, and the span of the last market-data record the
/// strategy got (`md`).
///
/// The time is the event's (a backtest, [`new`](Self::new)) or the wall clock (a live run,
/// [`wall`](Self::wall)). [`run`](crate::event_loop::run) sets both.
#[derive(Debug, Clone)]
pub struct SimClock(Arc<Stamps>);

#[derive(Debug)]
struct Stamps {
    wall: bool,
    now: AtomicI64,
    md_start: AtomicI64,
    md_end: AtomicI64,
}

/// `md_end` before the first record.
const NO_MD: i64 = i64::MIN;

impl SimClock {
    /// Lines are stamped with the time of the event being handled: a backtest's lines say when
    /// things happen in the data.
    pub fn new() -> Self {
        Self::stamped_with(false)
    }

    /// Lines are stamped with the wall clock, when they are written: a live run's lines say when
    /// things happened.
    pub fn wall() -> Self {
        Self::stamped_with(true)
    }

    fn stamped_with(wall: bool) -> Self {
        Self(Arc::new(Stamps {
            wall,
            now: AtomicI64::new(0),
            md_start: AtomicI64::new(0),
            md_end: AtomicI64::new(NO_MD),
        }))
    }

    /// The time of the event being handled, nanoseconds.
    pub fn set(&self, nanos: i64) {
        self.0.now.store(nanos, Ordering::Relaxed);
    }

    pub fn get(&self) -> i64 {
        self.0.now.load(Ordering::Relaxed)
    }

    /// The last market-data record the strategy got covers `span`: a candle from its open to its
    /// end.
    pub fn set_md(&self, span: Range<Timestamp>) {
        self.0.md_start.store(nanos(span.start), Ordering::Relaxed);
        self.0.md_end.store(nanos(span.end), Ordering::Relaxed);
    }

    /// `None` before the first record.
    pub fn md(&self) -> Option<Range<Timestamp>> {
        let end = self.0.md_end.load(Ordering::Relaxed);
        (end != NO_MD).then(|| timestamp(self.0.md_start.load(Ordering::Relaxed))..timestamp(end))
    }

    fn stamp(&self) -> Timestamp {
        match self.0.wall {
            true => Timestamp::now(),
            false => timestamp(self.get()),
        }
    }
}

impl Default for SimClock {
    fn default() -> Self {
        Self::new()
    }
}

fn nanos(ts: Timestamp) -> i64 {
    i64::try_from(ts.as_nanosecond())
        .expect("market-data timestamp outside the i64-nanosecond range (years 1677..2262)")
}

fn timestamp(nanos: i64) -> Timestamp {
    Timestamp::from_nanosecond(nanos.into()).expect("i64 nanoseconds are in range")
}

/// The diagnostics log's stamp: `<time> md=<start>/<end>`.
struct DiagStamp(SimClock);

impl FormatTime for DiagStamp {
    fn format_time(&self, w: &mut Writer<'_>) -> std::fmt::Result {
        write!(w, "{}", self.0.stamp())?;
        match self.0.md() {
            Some(md) => write!(w, " md={}/{}", md.start, md.end),
            None => Ok(()),
        }
    }
}

/// The execution log's line: `{"timestamp":"<time>","md":"<start>/<end>",` then the rest of the
/// line as `F` writes it, without its own timestamp.
struct ExecLine<F> {
    clock: SimClock,
    rest: F,
}

impl<S, N, F> FormatEvent<S, N> for ExecLine<F>
where
    S: Subscriber + for<'a> LookupSpan<'a>,
    N: for<'a> FormatFields<'a> + 'static,
    F: FormatEvent<S, N>,
{
    fn format_event(
        &self,
        ctx: &FmtContext<'_, S, N>,
        mut writer: Writer<'_>,
        event: &tracing::Event<'_>,
    ) -> std::fmt::Result {
        write!(writer, "{{\"timestamp\":\"{}\",", self.clock.stamp())?;
        if let Some(md) = self.clock.md() {
            write!(writer, "\"md\":\"{}/{}\",", md.start, md.end)?;
        }
        let mut rest = WithoutBrace {
            writer: writer.by_ref(),
            opened: false,
        };
        self.rest.format_event(ctx, Writer::new(&mut rest), event)
    }
}

/// Drops the `{` a JSON object starts with: it is already written.
struct WithoutBrace<'w> {
    writer: Writer<'w>,
    opened: bool,
}

impl std::fmt::Write for WithoutBrace<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        match self.opened {
            true => self.writer.write_str(s),
            false => {
                self.opened = true;
                self.writer.write_str(s.strip_prefix('{').unwrap_or(s))
            }
        }
    }
}

/// Sends all logging to two files in `dir`, the same for backtests and live runs:
///
/// - `{prefix}.exec.<date>.log`: the execution log. Every order-lifecycle line (target
///   [`oms::EXEC_TARGET`]) and nothing else, one JSON object per line, whatever `RUST_LOG` says.
/// - `{prefix}.diag.<date>.log`: the diagnostics log. Every other line, human-readable.
///   `RUST_LOG` sets its level (default `info`).
///
/// Both files start over every week, on Sunday at 00:00 UTC (wall clock); `<date>` is that
/// Sunday. Old files are never deleted. Writes block, so a line is on disk once the macro
/// returns: nothing is lost if the process dies.
///
/// Every line is stamped by `clock`: its time, then, once the strategy has had market data, the
/// span of the last record it got, as `md`. The exec log's line has it as a field:
///
/// ```text
/// {"timestamp":"2026-12-09T19:05:01.6Z","md":"2026-12-09T19:04:00Z/2026-12-09T19:05:00Z","level":"WARN",...}
/// ```
///
/// and the diagnostics log after the time:
///
/// ```text
/// 2026-12-09T19:05:01.6Z md=2026-12-09T19:04:00Z/2026-12-09T19:05:00Z  WARN feed error ...
/// ```
///
/// Give each process its own `prefix` (or `dir`): two processes writing to the same file
/// interleave or fail, on Windows especially.
///
/// Fails if `dir` can't be created or a global subscriber is already set.
pub fn init(
    clock: SimClock,
    dir: impl AsRef<Path>,
    prefix: &str,
) -> Result<(), Box<dyn Error + Send + Sync>> {
    init_with(clock, dir, prefix, Identity::new())
}

/// [`init`], with `extra` seeing every line too, whatever `RUST_LOG` says: for example one that
/// sends errors somewhere someone reads them. `None` is no extra layer.
pub fn init_with<L>(
    clock: SimClock,
    dir: impl AsRef<Path>,
    prefix: &str,
    extra: L,
) -> Result<(), Box<dyn Error + Send + Sync>>
where
    L: Layer<Registry> + Send + Sync + 'static,
{
    let dir = dir.as_ref();
    let weekly = |name: &str| WeeklyFile::new(dir, &format!("{prefix}.{name}"));
    tracing_subscriber::registry()
        .with(extra)
        .with(exec_layer(clock.clone(), weekly("exec")?))
        .with(diag_layer(clock, weekly("diag")?))
        .try_init()?;
    Ok(())
}

fn exec_layer<S, W>(clock: SimClock, writer: W) -> impl Layer<S>
where
    S: Subscriber + for<'a> LookupSpan<'a>,
    W: for<'w> MakeWriter<'w> + Send + Sync + 'static,
{
    let rest = fmt::format().json().without_time();
    fmt::layer()
        .fmt_fields(JsonFields::new())
        .event_format(ExecLine { clock, rest })
        .with_writer(writer)
        .with_filter(filter_fn(|meta| meta.target() == EXEC_TARGET))
}

fn diag_layer<S, W>(clock: SimClock, writer: W) -> impl Layer<S>
where
    S: Subscriber + for<'a> LookupSpan<'a>,
    W: for<'w> MakeWriter<'w> + Send + Sync + 'static,
{
    fmt::layer()
        .with_timer(DiagStamp(clock))
        .with_target(false)
        .with_ansi(false)
        .with_writer(writer)
        .with_filter(EnvFilter::try_from_default_env().unwrap_or_else(|_| "info".into()))
        .with_filter(filter_fn(|meta| meta.target() != EXEC_TARGET))
}

#[cfg(test)]
mod tests;
