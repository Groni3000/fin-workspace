//! Candles of a longer interval built out of shorter records: fixed intervals
//! ([`CandleAggregator`]), trading sessions ([`SessionAggregator`]) and weeks ([`WeekAggregator`]).

use std::ops::Range;

use jiff::{
    SignedDuration, Timestamp, ToSpan,
    civil::{Date, Time},
    tz::{AmbiguousOffset, TimeZone},
};

use crate::{Candle, HasEnd, HasVolume, Ohlcv, session::Session};

/// `time` on `date` in `tz`. A repeated time (DST ends) is the earlier one. A skipped time (DST
/// starts) counts from the start of the day: the day's first instant plus `time` since midnight.
fn local_to_utc(tz: &TimeZone, date: Date, time: Time) -> Timestamp {
    let local = tz.to_ambiguous_timestamp(date.to_datetime(time));
    match local.offset() {
        AmbiguousOffset::Gap { .. } => {
            let start_of_day = date
                .to_zoned_datetime(tz.clone())
                .and_then(|day| day.start_of_day())
                .expect("every date has a start of day")
                .timestamp();
            start_of_day + Time::midnight().duration_until(time)
        }
        AmbiguousOffset::Unambiguous { .. } | AmbiguousOffset::Fold { .. } => {
            local.earlier().expect("a local time in range")
        }
    }
}

/// Fixed-interval OHLCV aggregation. The grid restarts at `bucket_origin` local time each day
/// (local midnight when unset), so a bucket always opens exactly at the origin regardless of DST.
/// A bar ends an interval after it starts, or at the next origin if that comes first.
#[derive(Debug)]
pub struct CandleAggregator {
    interval: i64,
    origin: Time,
    tz: TimeZone,
    candle: Option<Ohlcv>,
    /// Cached `[this origin, next origin)` in UTC; avoids a tz lookup per record.
    window: Option<(Timestamp, Timestamp)>,
    last_ts: Timestamp,
}

impl CandleAggregator {
    pub fn new(interval: SignedDuration, bucket_origin: Option<Time>, tz: TimeZone) -> Self {
        let interval = interval.as_secs();
        assert!(interval > 0, "interval must be positive");
        Self {
            interval,
            origin: bucket_origin.unwrap_or(Time::midnight()),
            tz,
            candle: None,
            window: None,
            last_ts: Timestamp::MIN,
        }
    }

    pub fn candle(&self) -> Option<&Ohlcv> {
        self.candle.as_ref()
    }

    /// Emit the in-progress bar without waiting for the next bucket.
    pub fn flush(&mut self) -> Option<Ohlcv> {
        self.candle.take()
    }

    /// The last `origin` at or before `ts`, and the next one. No timezone lookup while `ts`
    /// stays inside the cached window.
    fn day(&mut self, ts: Timestamp) -> (Timestamp, Timestamp) {
        if let Some((start, end)) = self.window
            && ts >= start
            && ts < end
        {
            return (start, end);
        }
        let date = self.tz.to_datetime(ts).date();
        let today = local_to_utc(&self.tz, date, self.origin);
        let (start, end) = if ts < today {
            let yesterday = date.yesterday().expect("date is not MIN");
            (local_to_utc(&self.tz, yesterday, self.origin), today)
        } else {
            let tomorrow = date.tomorrow().expect("date is not MAX");
            (today, local_to_utc(&self.tz, tomorrow, self.origin))
        };
        self.window = Some((start, end));

        (start, end)
    }

    fn bucket(&mut self, ts: Timestamp) -> Range<Timestamp> {
        let (origin, next_origin) = self.day(ts);
        // `origin <= ts` by construction, so plain flooring is enough.
        let floored = ts.duration_since(origin).as_secs() / self.interval * self.interval;
        let start = origin + SignedDuration::from_secs(floored);
        let end = start + SignedDuration::from_secs(self.interval);
        start..end.min(next_origin)
    }

    /// Updates the aggregator with a new candle, returning the aggregated bar if it completes a bucket.
    pub fn update<C: Candle + HasVolume>(&mut self, c: &C) -> Option<Ohlcv> {
        let ts = c.timestamp();
        debug_assert!(ts >= self.last_ts, "input stream must be ordered");
        self.last_ts = ts;
        match &mut self.candle {
            Some(cur) if ts < cur.end() => {
                cur.merge(c);
                None
            }
            _ => {
                let bucket = self.bucket(ts);
                self.candle.replace(Ohlcv::seed(bucket, c))
            }
        }
    }

    pub fn interval(&self) -> i64 {
        self.interval
    }
}

/// One bar per trading day of a [`Session`], from its open to its close. A bar is stamped at the
/// open, so its local date is the evening before for a session that opens then.
///
/// Records outside the session are left out: after the close, in a break, or on a day that
/// doesn't trade.
#[derive(Debug)]
pub struct SessionAggregator {
    session: Session,
    candle: Option<Ohlcv>,
    /// When the last record's span ends; until then, no need to ask the session.
    span_end: Timestamp,
    outside_session: u64,
    last_ts: Timestamp,
}

impl SessionAggregator {
    pub fn new(session: Session) -> Self {
        Self {
            session,
            candle: None,
            span_end: Timestamp::MIN,
            outside_session: 0,
            last_ts: Timestamp::MIN,
        }
    }

    pub fn candle(&self) -> Option<&Ohlcv> {
        self.candle.as_ref()
    }

    /// Records left out; a non-zero count on liquid data means the session is misconfigured.
    pub fn outside_session(&self) -> u64 {
        self.outside_session
    }

    pub fn flush(&mut self) -> Option<Ohlcv> {
        self.candle.take()
    }

    pub fn update<C: Candle + HasVolume>(&mut self, c: &C) -> Option<Ohlcv> {
        let ts = c.timestamp();
        debug_assert!(ts >= self.last_ts, "input stream must be ordered");
        self.last_ts = ts;
        if ts >= self.span_end {
            if !self.session.contains(ts) {
                self.outside_session += 1;
                return None;
            }
            self.span_end = self.session.span_end(ts);
        }
        match &mut self.candle {
            Some(cur) if ts < cur.end() => {
                cur.merge(c);
                None
            }
            _ => {
                let day = self.session.trade_date(ts);
                let span = self.session.open_of(day)..self.session.close_of(day);
                self.candle.replace(Ohlcv::seed(span, c))
            }
        }
    }
}

/// Daily bars into Sunday-start weeks (Sun->Sat), matching pandas `to_period("W-SAT")`. ISO weeks
/// would shear a Sunday-evening futures open into the previous week. A bar ends at the next
/// Sunday's local midnight, whenever its last day closed.
#[derive(Debug)]
pub struct WeekAggregator {
    tz: TimeZone,
    candle: Option<Ohlcv>,
    last_ts: Timestamp,
}

impl WeekAggregator {
    pub fn new(tz: TimeZone) -> Self {
        Self {
            tz,
            candle: None,
            last_ts: Timestamp::MIN,
        }
    }

    pub fn candle(&self) -> Option<&Ohlcv> {
        self.candle.as_ref()
    }

    pub fn flush(&mut self) -> Option<Ohlcv> {
        self.candle.take()
    }

    /// The local midnight that ends the week of `ts`.
    fn week_end(&self, ts: Timestamp) -> Timestamp {
        let date = self.tz.to_datetime(ts).date();
        let sunday = date - date.weekday().to_sunday_zero_offset().days();
        local_to_utc(&self.tz, sunday + 7.days(), Time::midnight())
    }

    pub fn update<C: Candle + HasVolume>(&mut self, daily: &C) -> Option<Ohlcv> {
        let ts = daily.timestamp();
        debug_assert!(ts >= self.last_ts, "input stream must be ordered");
        self.last_ts = ts;
        match &mut self.candle {
            Some(cur) if ts < cur.end() => {
                cur.merge(daily);
                None
            }
            _ => {
                let end = self.week_end(ts);
                self.candle.replace(Ohlcv::seed(ts..end, daily))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::HasTimestamp;
    use jiff::civil::{Weekday, datetime, time};
    use tradeprim::{price::Price, volume::Volume};

    fn eastern() -> TimeZone {
        TimeZone::get("America/New_York").expect("the tz database has America/New_York")
    }

    fn p(s: &str) -> Price {
        Price::from_str_unchecked(s)
    }

    /// A bar at `local` on `date` in eastern(), with all four prices equal.
    fn at(date: (i16, i8, i8), time: (i8, i8, i8), price: &str, volume: u64) -> Ohlcv {
        let local = datetime(date.0, date.1, date.2, time.0, time.1, time.2, 0);
        let ts = eastern().to_ambiguous_timestamp(local).earlier().unwrap();

        ohlc(ts, price, price, price, price, volume)
    }

    /// A one-minute candle.
    fn ohlc(ts: Timestamp, open: &str, high: &str, low: &str, close: &str, volume: u64) -> Ohlcv {
        Ohlcv::new(
            ts..ts + SignedDuration::from_mins(1),
            p(open),
            p(high),
            p(low),
            p(close),
            Volume::from_units(volume),
        )
    }

    fn utc(date: (i16, i8, i8), time: (i8, i8, i8)) -> Timestamp {
        datetime(date.0, date.1, date.2, time.0, time.1, time.2, 0)
            .to_zoned_datetime(TimeZone::UTC)
            .unwrap()
            .timestamp()
    }

    // --- DST: the two bugs I encountered ---

    /// Fall-back 2008-11-02: 01:30 EDT and 01:30 EST are two real instants an hour apart and
    /// must not collapse into one bucket.
    #[test]
    fn fall_back_does_not_collapse_repeated_local_hour() {
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), None, eastern());
        // 01:30 EDT = 05:30Z, 01:30 EST = 06:30Z.
        let first = ohlc(utc((2008, 11, 2), (5, 30, 0)), "1", "1", "1", "1", 1);
        let second = ohlc(utc((2008, 11, 2), (6, 30, 0)), "2", "2", "2", "2", 1);

        assert!(agg.update(&first).is_none());
        let completed = agg.update(&second).expect("second bar opens a new bucket");
        assert_eq!(completed.close(), p("1"));
        assert_eq!(completed.volume(), Volume::from_units(1));
    }

    /// The 25-hour fall-back day still yields whole buckets, and the last one ends at midnight.
    #[test]
    fn fall_back_day_grid_reaches_next_midnight() {
        let mut agg = CandleAggregator::new(SignedDuration::from_hours(1), None, eastern());
        // 23:30 EST = 04:30Z on the 3rd; the day started at 04:00Z on the 2nd (25h).
        let last = ohlc(utc((2008, 11, 3), (4, 30, 0)), "1", "1", "1", "1", 1);
        agg.update(&last);

        assert_eq!(
            agg.candle().unwrap().timestamp(),
            utc((2008, 11, 3), (4, 0, 0))
        );
        // Next local midnight opens a fresh day anchor.
        let midnight = ohlc(utc((2008, 11, 3), (5, 0, 0)), "2", "2", "2", "2", 1);
        let completed = agg.update(&midnight).expect("new day, new bucket");
        assert_eq!(completed.timestamp(), utc((2008, 11, 3), (4, 0, 0)));
        assert_eq!(
            agg.candle().unwrap().timestamp(),
            utc((2008, 11, 3), (5, 0, 0))
        );
    }

    /// Spring-forward 2008-03-09: 02:00-03:00 local does not exist, so the grid must jump.
    #[test]
    fn spring_forward_skips_missing_hour() {
        let mut agg = CandleAggregator::new(SignedDuration::from_hours(1), None, eastern());
        // 01:30 EST = 06:30Z, 03:30 EDT = 07:30Z: adjacent real hours.
        let before = ohlc(utc((2008, 3, 9), (6, 30, 0)), "1", "1", "1", "1", 1);
        let after = ohlc(utc((2008, 3, 9), (7, 30, 0)), "2", "2", "2", "2", 1);

        agg.update(&before);
        assert_eq!(
            agg.candle().unwrap().timestamp(),
            utc((2008, 3, 9), (6, 0, 0))
        );
        let completed = agg.update(&after).expect("next hour bucket");
        assert_eq!(completed.close(), p("1"));
        assert_eq!(
            agg.candle().unwrap().timestamp(),
            utc((2008, 3, 9), (7, 0, 0))
        );
    }

    // --- Grid origin ---

    /// With origin 18:00 and a 15m interval the RB halt (17:00-18:00) sits on a boundary, so
    /// no bucket spans it.
    #[test]
    fn origin_aligned_grid_does_not_span_the_halt() {
        let origin = time(18, 0, 0, 0);
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), Some(origin), eastern());

        let before_close = at((2025, 6, 10), (16, 58, 0), "1", 1);
        let after_open = at((2025, 6, 10), (18, 1, 0), "2", 1);

        agg.update(&before_close);
        assert_eq!(
            agg.candle().unwrap().timestamp(),
            at((2025, 6, 10), (16, 45, 0), "0", 0).timestamp()
        );
        let completed = agg.update(&after_open).expect("new bucket after the halt");
        assert_eq!(completed.close(), p("1"));
        assert_eq!(
            agg.candle().unwrap().timestamp(),
            at((2025, 6, 10), (18, 0, 0), "0", 0).timestamp()
        );
    }

    /// 90m does not divide eastern()'s -4h offset, so the grid only lands on local 09:00 if it is
    /// anchored at local midnight. A UTC-anchored grid gives 09:30.
    #[test]
    fn grid_is_anchored_at_local_midnight() {
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(90), None, eastern());

        agg.update(&at((2025, 6, 10), (10, 0, 0), "1", 1));

        assert_eq!(
            agg.candle().unwrap().timestamp(),
            at((2025, 6, 10), (9, 0, 0), "0", 0).timestamp()
        );
    }

    /// The grid follows local 18:00 across DST; a UTC-anchored grid would drift by an hour.
    #[test]
    fn origin_holds_local_time_across_dst() {
        let origin = time(18, 0, 0, 0);

        for date in [(2025, 1, 10), (2025, 6, 10)] {
            let mut agg =
                CandleAggregator::new(SignedDuration::from_mins(15), Some(origin), eastern());
            agg.update(&at(date, (18, 1, 0), "1", 1));

            assert_eq!(
                agg.candle().unwrap().timestamp(),
                at(date, (18, 0, 0), "0", 0).timestamp(),
                "{date:?}"
            );
        }
    }

    /// On the 23-hour spring-forward day the origin still lands on local 18:00.
    #[test]
    fn origin_lands_on_local_open_on_spring_forward_day() {
        let origin = time(18, 0, 0, 0);
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), Some(origin), eastern());

        agg.update(&at((2008, 3, 9), (18, 5, 0), "1", 1));

        assert_eq!(
            agg.candle().unwrap().timestamp(),
            utc((2008, 3, 9), (22, 0, 0))
        );
    }

    /// An interval that does not divide the DST shift still opens a bucket exactly at the origin;
    /// a midnight-anchored grid gave 17:30 here.
    #[test]
    fn non_dividing_interval_still_opens_at_origin_on_spring_forward() {
        let origin = time(18, 0, 0, 0);

        for date in [(2008, 3, 8), (2008, 3, 9)] {
            let mut agg =
                CandleAggregator::new(SignedDuration::from_mins(90), Some(origin), eastern());
            agg.update(&at(date, (18, 0, 0), "1", 1));

            assert_eq!(
                agg.candle().unwrap().timestamp(),
                at(date, (18, 0, 0), "0", 0).timestamp(),
                "{date:?}"
            );
        }
    }

    /// The clocks go forward on 2008-03-09, so the day has 23 hours: fifteen 90-minute bars and a
    /// last one of 30 minutes. The record at midnight opens the next day's first bar. All times
    /// are New York's.
    #[test]
    fn a_bar_ends_with_its_interval_or_at_the_next_origin() {
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(90), None, eastern());
        let local = |ts, format| eastern().to_datetime(ts).strftime(format).to_string();
        let mut bars = Vec::new();
        for (date, time) in [
            ((2008, 3, 9), (22, 15, 0)),
            ((2008, 3, 9), (23, 45, 0)),
            ((2008, 3, 10), (0, 0, 0)),
        ] {
            agg.update(&at(date, time, "1", 1));
            let bar = agg.candle().unwrap();
            bars.push(format!(
                "{} -> {}",
                local(bar.timestamp(), "%Y-%m-%d %H:%M"),
                local(bar.end(), "%H:%M")
            ));
        }
        assert_eq!(
            bars,
            [
                "2008-03-09 22:00 -> 23:30",
                "2008-03-09 23:30 -> 00:00",
                "2008-03-10 00:00 -> 01:30",
            ]
        );
    }

    /// A record earlier in the day than the origin belongs to the previous day's anchor.
    #[test]
    fn record_before_origin_uses_previous_anchor() {
        let origin = time(18, 0, 0, 0);
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), Some(origin), eastern());

        agg.update(&at((2025, 6, 10), (9, 37, 0), "1", 1));

        assert_eq!(
            agg.candle().unwrap().timestamp(),
            at((2025, 6, 10), (9, 30, 0), "0", 0).timestamp()
        );
    }

    // --- Ordering ---

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "input stream must be ordered")]
    fn out_of_order_record_trips_the_assert() {
        let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), None, eastern());

        agg.update(&at((2025, 6, 10), (10, 16, 0), "1", 1));
        agg.update(&at((2025, 6, 10), (10, 5, 0), "2", 1));
    }

    // --- Sessions ---

    const WEEKDAYS: [Weekday; 5] = [
        Weekday::Monday,
        Weekday::Tuesday,
        Weekday::Wednesday,
        Weekday::Thursday,
        Weekday::Friday,
    ];

    fn weekdays(open: Time, close: Time) -> Session {
        Session::new(eastern(), open, close, &WEEKDAYS).unwrap()
    }

    /// Sunday evening and Monday morning are one session. Its bar runs from the open to the
    /// close, not from its first record to its last.
    #[test]
    fn an_overnight_session_is_one_bar_from_open_to_close() {
        let mut agg = SessionAggregator::new(weekdays(time(18, 0, 0, 0), time(17, 0, 0, 0)));

        assert!(agg.update(&at((2025, 6, 8), (18, 3, 0), "1", 1)).is_none());
        assert!(agg.update(&at((2025, 6, 9), (9, 30, 0), "2", 1)).is_none());
        let monday = agg
            .update(&at((2025, 6, 9), (18, 0, 0), "3", 1))
            .expect("the second session closes the first");

        assert_eq!((monday.open(), monday.close()), (p("1"), p("2")));
        assert_eq!(
            (monday.timestamp(), monday.end()),
            (
                at((2025, 6, 8), (18, 0, 0), "0", 0).timestamp(),
                at((2025, 6, 9), (17, 0, 0), "0", 0).timestamp(),
            )
        );
    }

    /// The morning's records and the afternoon's make one bar, without the one in the break.
    #[test]
    fn a_break_does_not_split_the_bar() {
        let session = weekdays(time(9, 30, 0, 0), time(16, 0, 0, 0))
            .with_break(time(12, 0, 0, 0), time(13, 0, 0, 0))
            .unwrap();
        let mut agg = SessionAggregator::new(session);

        for (time, price) in [((11, 59, 0), "1"), ((12, 0, 0), "9"), ((13, 0, 0), "2")] {
            assert!(agg.update(&at((2025, 6, 13), time, price, 1)).is_none());
        }
        let bar = agg.candle().unwrap();
        assert_eq!((bar.high(), bar.close()), (p("2"), p("2")));
        assert_eq!(bar.volume(), Volume::from_units(2));
    }

    /// Before the open, in the break, at the close and on a Saturday.
    #[test]
    fn records_outside_the_session_are_counted_not_aggregated() {
        let session = weekdays(time(9, 30, 0, 0), time(16, 0, 0, 0))
            .with_break(time(12, 0, 0, 0), time(13, 0, 0, 0))
            .unwrap();
        let mut agg = SessionAggregator::new(session);

        for (date, time) in [
            ((2025, 6, 13), (8, 0, 0)),
            ((2025, 6, 13), (12, 30, 0)),
            ((2025, 6, 13), (16, 0, 0)),
            ((2025, 6, 14), (10, 0, 0)),
        ] {
            assert!(agg.update(&at(date, time, "1", 1)).is_none());
            assert!(agg.candle().is_none(), "{date:?} {time:?}");
        }
        assert_eq!(agg.outside_session(), 4);
    }

    // --- Weeks ---

    /// A Sunday-evening open starts the week; the Friday session closes it.
    #[test]
    fn sunday_open_starts_the_week() {
        let mut week = WeekAggregator::new(eastern());
        let sunday = at((2025, 6, 8), (18, 0, 0), "1", 1);
        let friday = at((2025, 6, 13), (18, 0, 0), "2", 1);

        assert!(week.update(&sunday).is_none());
        assert!(week.update(&friday).is_none());

        let next_sunday = at((2025, 6, 15), (18, 0, 0), "3", 1);
        let completed = week.update(&next_sunday).expect("new week");
        assert_eq!(completed.open(), p("1"));
        assert_eq!(completed.close(), p("2"));
        assert_eq!(completed.timestamp(), sunday.timestamp());
    }

    /// Days that open at midnight, as on a market that never closes: Saturday's is the week's
    /// last, Sunday's opens the next. The clocks go forward within the second week.
    #[test]
    fn a_week_ends_at_the_next_sundays_midnight() {
        let mut week = WeekAggregator::new(eastern());
        let midnight = |date| at(date, (0, 0, 0), "1", 1);

        assert!(week.update(&midnight((2025, 3, 7))).is_none());
        assert!(week.update(&midnight((2025, 3, 8))).is_none());
        let sunday = midnight((2025, 3, 9));
        let first = week.update(&sunday).expect("new week");
        assert_eq!(first.end(), sunday.timestamp());
        assert_eq!(
            week.candle().unwrap().end(),
            midnight((2025, 3, 16)).timestamp()
        );
    }

    mod preserve_behavior {
        use super::*;

        #[test]
        fn merges_ohlcv_within_a_bucket() {
            let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), None, eastern());
            let base = at((2025, 6, 10), (10, 0, 0), "0", 0).timestamp();

            agg.update(&ohlc(base, "10", "12", "9", "11", 5));
            agg.update(&ohlc(
                base + SignedDuration::from_mins(1),
                "11",
                "15",
                "8",
                "14",
                7,
            ));
            let completed = agg
                .update(&at((2025, 6, 10), (10, 15, 0), "20", 1))
                .expect("bucket rolled");

            assert_eq!(completed.open(), p("10"));
            assert_eq!(completed.high(), p("15"));
            assert_eq!(completed.low(), p("8"));
            assert_eq!(completed.close(), p("14"));
            assert_eq!(completed.volume(), Volume::from_units(12));
        }

        #[test]
        fn first_record_emits_nothing() {
            let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), None, eastern());

            assert!(agg.update(&at((2025, 6, 10), (10, 0, 0), "1", 1)).is_none());
        }

        #[test]
        fn flush_emits_the_open_bucket() {
            let mut agg = CandleAggregator::new(SignedDuration::from_mins(15), None, eastern());
            agg.update(&at((2025, 6, 10), (10, 0, 0), "1", 3));

            let flushed = agg.flush().expect("in-progress bar");
            assert_eq!(flushed.volume(), Volume::from_units(3));
            assert!(agg.flush().is_none());
        }

        #[test]
        fn session_chains_into_week() {
            let hours = weekdays(time(18, 0, 0, 0), time(17, 0, 0, 0));
            let mut session = SessionAggregator::new(hours);
            let mut week = WeekAggregator::new(eastern());

            for (date, price) in [
                ((2025, 6, 8), "1"),
                ((2025, 6, 9), "2"),
                ((2025, 6, 10), "3"),
            ] {
                if let Some(daily) = session.update(&at(date, (18, 0, 0), price, 1)) {
                    week.update(&daily);
                }
            }

            assert_eq!(week.candle().unwrap().open(), p("1"));
            assert_eq!(week.candle().unwrap().volume(), Volume::from_units(2));
        }
    }
}
