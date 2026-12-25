//! A source of market-data records.

use std::{
    error::Error,
    fmt::Debug,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use jiff::Timestamp;

use crate::record::HasTimestamp;

/// A fallible stream of market-data records.
///
/// Blanket-implemented for every `Iterator<Item = Result<R, E>>` whose record
/// has at least a [`HasTimestamp`] and whose error is an [`Error`]. What else the records must
/// say is up to whoever reads them.
pub trait MarketData: Iterator<Item = Result<Self::Record, Self::Error>> {
    type Record: Debug + HasTimestamp;
    type Error;
}

impl<T, R, E> MarketData for T
where
    T: Iterator<Item = Result<R, E>>,
    R: Debug + HasTimestamp,
    E: Error,
{
    type Record = R;
    type Error = E;
}

/// The records of `md` whose time `keep` says yes to; the rest are dropped. Errors pass
/// through. How many records it saw and kept is in the [`Counts`] [`Kept::new`] hands back,
/// to be read after whoever consumes the stream is done.
///
/// ```ignore
/// let (md, counts) = Kept::new(md, move |at| session.contains(at));
/// // ... run on `md` ...
/// tracing::info!(seen = counts.seen(), kept = counts.kept());
/// ```
#[derive(Debug)]
pub struct Kept<M, F> {
    md: M,
    keep: F,
    counts: Counts,
}

impl<M, F> Kept<M, F> {
    pub fn new(md: M, keep: F) -> (Self, Counts) {
        let counts = Counts::default();
        let kept = Self {
            md,
            keep,
            counts: counts.clone(),
        };
        (kept, counts)
    }
}

impl<M, R, E, F> Iterator for Kept<M, F>
where
    M: Iterator<Item = Result<R, E>>,
    R: HasTimestamp,
    F: FnMut(Timestamp) -> bool,
{
    type Item = Result<R, E>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let record = match self.md.next()? {
                Ok(record) => record,
                Err(e) => return Some(Err(e)),
            };
            self.counts.0.seen.fetch_add(1, Ordering::Relaxed);
            if (self.keep)(record.timestamp()) {
                self.counts.0.kept.fetch_add(1, Ordering::Relaxed);
                return Some(Ok(record));
            }
        }
    }
}

/// What a [`Kept`] has seen and kept so far. Clones share the counts.
#[derive(Debug, Clone, Default)]
pub struct Counts(Arc<Inner>);

#[derive(Debug, Default)]
struct Inner {
    seen: AtomicU64,
    kept: AtomicU64,
}

impl Counts {
    /// Records seen, errors not counted.
    pub fn seen(&self) -> u64 {
        self.0.seen.load(Ordering::Relaxed)
    }

    /// Records handed on.
    pub fn kept(&self) -> u64 {
        self.0.kept.load(Ordering::Relaxed)
    }
}

#[cfg(test)]
mod tests {
    use std::fmt;

    use super::*;

    #[derive(Debug)]
    struct At(i64);

    impl HasTimestamp for At {
        fn timestamp(&self) -> Timestamp {
            Timestamp::from_second(self.0).unwrap()
        }
    }

    #[derive(Debug)]
    struct Broken;

    impl fmt::Display for Broken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("broken")
        }
    }

    impl Error for Broken {}

    type Stream = Kept<std::array::IntoIter<Result<At, Broken>, 7>, fn(Timestamp) -> bool>;

    fn even(at: Timestamp) -> bool {
        at.as_second() % 2 == 0
    }

    /// Seconds 1 to 6 with an error after 3; even seconds are kept.
    fn kept() -> (Stream, Counts) {
        let records = [
            Ok(At(1)),
            Ok(At(2)),
            Ok(At(3)),
            Err(Broken),
            Ok(At(4)),
            Ok(At(5)),
            Ok(At(6)),
        ];
        Kept::new(records.into_iter(), even as fn(Timestamp) -> bool)
    }

    #[test]
    fn only_the_times_kept_go_on_and_errors_pass() {
        let (md, _) = kept();
        let out: Vec<String> = md
            .map(|record| record.map_or_else(|e| e.to_string(), |at| at.0.to_string()))
            .collect();
        assert_eq!(out, ["2", "broken", "4", "6"]);
    }

    #[test]
    fn the_counts_are_read_after_the_stream_is_gone() {
        let (md, counts) = kept();
        assert_eq!((counts.seen(), counts.kept()), (0, 0));
        drop(md.collect::<Vec<_>>());
        assert_eq!((counts.seen(), counts.kept()), (6, 3));
    }

    #[test]
    fn nothing_is_read_before_it_is_asked_for() {
        let (mut md, counts) = kept();
        assert_eq!(counts.seen(), 0);
        md.next();
        assert_eq!((counts.seen(), counts.kept()), (2, 1));
    }
}
