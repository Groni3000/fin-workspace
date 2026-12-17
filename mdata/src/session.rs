//! An exchange's trading hours: when a market trades, and which trading day a time belongs to.
//!
//! Every fact comes from the caller: the time zone, the open and close, any breaks, and the
//! days that trade. Nothing here knows an exchange's hours, holidays or early closes.

use std::fmt;

use jiff::{
    SignedDuration, Timestamp,
    civil::{Date, Time, Weekday},
    tz::TimeZone,
};

const DAY: SignedDuration = SignedDuration::from_hours(24);

/// One trading day's hours, the same every day: from `open` to `close` in the exchange's time
/// zone, less any breaks, on the days that trade. A session shorter than a day may cross
/// midnight: CME's ES opens at 17:00 Chicago and closes at 16:00 the next day.
///
/// **The trading day** of a time is the day the session it belongs to closes on: ES's Monday
/// 17:00 is Tuesday's, LE's 09:00 is that day's. A time outside every session belongs to the
/// session that opened last before it: ES's 16:30 to the session that just closed, LE's 07:00
/// to the day before. This is how CME, CBOT and NYMEX count their trade dates.
///
/// **Local times** that a clock change makes ambiguous are taken as jiff's `compatible` rule
/// has them: a repeated time is its first occurrence, a skipped one the moment after the jump.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Session {
    tz: TimeZone,
    open: Time,
    close: Time,
    /// In order through the trading day.
    breaks: Vec<(Time, Time)>,
    /// By [`Weekday::to_monday_zero_offset`]: whether that trading day trades.
    days: [bool; 7],
}

/// Why a time is outside the session.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outside {
    /// Its trading day doesn't trade: a weekend, when only Monday to Friday do.
    NoTrading,
    /// Between the close and the next open.
    Closed,
    /// In a break within the session.
    Break,
}

/// A session that can't be.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionError {
    /// The open and the close are the same time.
    NoLength(Time),
    /// A break that isn't within the session, after the open and before the close.
    BreakOutside { start: Time, end: Time },
    /// A break that starts before the one added last ends.
    BreaksOverlap { start: Time, end: Time },
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SessionError::NoLength(time) => write!(f, "a session opening and closing at {time}"),
            SessionError::BreakOutside { start, end } => {
                write!(f, "the break {start}-{end} is not within the session")
            }
            SessionError::BreaksOverlap { start, end } => {
                write!(
                    f,
                    "the break {start}-{end} starts before the previous one ends"
                )
            }
        }
    }
}

impl std::error::Error for SessionError {}

impl Session {
    /// From `open` to `close` in `tz`, on the trading days in `days`. A `close` at or before
    /// `open` is on the next day.
    pub fn new(
        tz: TimeZone,
        open: Time,
        close: Time,
        days: &[Weekday],
    ) -> Result<Self, SessionError> {
        if open == close {
            return Err(SessionError::NoLength(open));
        }
        let mut trades = [false; 7];
        for day in days {
            trades[day.to_monday_zero_offset() as usize] = true;
        }
        Ok(Self {
            tz,
            open,
            close,
            breaks: Vec::new(),
            days: trades,
        })
    }

    /// With a break from `start` to `end`, after any added before it.
    pub fn with_break(mut self, start: Time, end: Time) -> Result<Self, SessionError> {
        let (from, to) = (self.offset(start), self.offset(end));
        if from == SignedDuration::ZERO || to <= from || to >= self.length() {
            return Err(SessionError::BreakOutside { start, end });
        }
        if self
            .breaks
            .last()
            .is_some_and(|(_, last)| from < self.offset(*last))
        {
            return Err(SessionError::BreaksOverlap { start, end });
        }
        self.breaks.push((start, end));
        Ok(self)
    }

    pub fn tz(&self) -> &TimeZone {
        &self.tz
    }

    /// The open's local time.
    pub fn open_time(&self) -> Time {
        self.open
    }

    /// The close's local time.
    pub fn close_time(&self) -> Time {
        self.close
    }

    /// The breaks' local times, in order through the trading day.
    pub fn breaks(&self) -> &[(Time, Time)] {
        &self.breaks
    }

    /// From the open to the close, breaks included, by the clock: 23 hours for 17:00-16:00.
    pub fn length(&self) -> SignedDuration {
        self.offset(self.close)
    }

    /// The trading day `at` belongs to: the day its session closes on.
    pub fn trade_date(&self, at: Timestamp) -> Date {
        let date = self.tz.to_datetime(at).date();
        let opened = if at >= self.local(date, self.open) {
            date
        } else {
            yesterday(date)
        };
        if self.crosses_midnight() {
            tomorrow(opened)
        } else {
            opened
        }
    }

    /// Whether `at` is in the session.
    pub fn contains(&self, at: Timestamp) -> bool {
        self.outside(at).is_none()
    }

    /// Why `at` is outside the session; `None` if it is in.
    pub fn outside(&self, at: Timestamp) -> Option<Outside> {
        let date = self.trade_date(at);
        if !self.days[date.weekday().to_monday_zero_offset() as usize] {
            return Some(Outside::NoTrading);
        }
        if at >= self.close_of(date) {
            return Some(Outside::Closed);
        }
        if self
            .breaks
            .iter()
            .any(|(start, end)| self.within(date, *start) <= at && at < self.within(date, *end))
        {
            return Some(Outside::Break);
        }
        None
    }

    /// Which span of its trading day `at` is in, from 0: the breaks split the session into
    /// spans. `None` outside the session.
    pub fn span(&self, at: Timestamp) -> Option<usize> {
        if !self.contains(at) {
            return None;
        }
        let date = self.trade_date(at);
        Some(
            self.breaks
                .iter()
                .filter(|(start, _)| self.within(date, *start) <= at)
                .count(),
        )
    }

    /// When the span `at` is in ends: at the next break, or the close. In a break, when the
    /// span after it ends; after the close, the close.
    pub fn span_end(&self, at: Timestamp) -> Timestamp {
        let date = self.trade_date(at);
        self.breaks
            .iter()
            .map(|(start, _)| self.within(date, *start))
            .find(|start| *start > at)
            .unwrap_or_else(|| self.close_of(date))
    }

    /// When trading day `date` opens: the open on the day before it if the session crosses
    /// midnight, on `date` otherwise.
    pub fn open_of(&self, date: Date) -> Timestamp {
        self.within(date, self.open)
    }

    /// When trading day `date` closes.
    pub fn close_of(&self, date: Date) -> Timestamp {
        self.within(date, self.close)
    }

    /// `time` on `date` in the session's time zone.
    pub fn local(&self, date: Date, time: Time) -> Timestamp {
        self.tz
            .to_ambiguous_timestamp(date.to_datetime(time))
            .compatible()
            .expect("a date's local time is in range")
    }

    /// When it is `time` within trading day `date`'s session.
    fn within(&self, date: Date, time: Time) -> Timestamp {
        let day = if self.crosses_midnight() && time >= self.open {
            yesterday(date)
        } else {
            date
        };
        self.local(day, time)
    }

    fn crosses_midnight(&self) -> bool {
        self.close <= self.open
    }

    /// From the open to `time`, by the clock, within a day.
    fn offset(&self, time: Time) -> SignedDuration {
        let offset = self.open.duration_until(time);
        if offset < SignedDuration::ZERO {
            offset + DAY
        } else {
            offset
        }
    }
}

fn yesterday(date: Date) -> Date {
    date.yesterday()
        .expect("a trading day is never the first date")
}

fn tomorrow(date: Date) -> Date {
    date.tomorrow()
        .expect("a trading day is never the last date")
}

#[cfg(test)]
mod tests {
    use jiff::civil::{date, time};

    use super::*;

    const WEEKDAYS: [Weekday; 5] = [
        Weekday::Monday,
        Weekday::Tuesday,
        Weekday::Wednesday,
        Weekday::Thursday,
        Weekday::Friday,
    ];

    fn chicago() -> TimeZone {
        TimeZone::get("America/Chicago").unwrap()
    }

    /// CME ES: 17:00-16:00, crossing midnight.
    fn es() -> Session {
        Session::new(chicago(), time(17, 0, 0, 0), time(16, 0, 0, 0), &WEEKDAYS).unwrap()
    }

    /// CME LE: 08:30-13:05, within the day.
    fn le() -> Session {
        Session::new(chicago(), time(8, 30, 0, 0), time(13, 5, 0, 0), &WEEKDAYS).unwrap()
    }

    /// CBOT ZS: 19:00-13:20, with a break 07:45-08:30.
    fn zs() -> Session {
        Session::new(chicago(), time(19, 0, 0, 0), time(13, 20, 0, 0), &WEEKDAYS)
            .unwrap()
            .with_break(time(7, 45, 0, 0), time(8, 30, 0, 0))
            .unwrap()
    }

    /// `hh:mm` on `y-m-d` in Chicago.
    fn ct(y: i16, m: i8, d: i8, hh: i8, mm: i8) -> Timestamp {
        chicago()
            .to_ambiguous_timestamp(date(y, m, d).at(hh, mm, 0, 0))
            .compatible()
            .unwrap()
    }

    /// `at`'s trading day and whether it's in, as text.
    fn seen(session: &Session, at: Timestamp) -> String {
        match session.outside(at) {
            None => format!("{} in", session.trade_date(at)),
            Some(why) => format!("{} {why:?}", session.trade_date(at)),
        }
    }

    #[test]
    fn a_session_crossing_midnight_closes_on_the_next_day() {
        let es = es();
        // Monday 2026-12-14.
        assert_eq!(seen(&es, ct(2026, 12, 14, 16, 59)), "2026-12-14 Closed");
        assert_eq!(seen(&es, ct(2026, 12, 14, 17, 0)), "2026-12-15 in");
        assert_eq!(seen(&es, ct(2026, 12, 15, 0, 30)), "2026-12-15 in");
        assert_eq!(seen(&es, ct(2026, 12, 15, 15, 59)), "2026-12-15 in");
        assert_eq!(seen(&es, ct(2026, 12, 15, 16, 0)), "2026-12-15 Closed");
        assert_eq!(es.length(), SignedDuration::from_hours(23));
    }

    #[test]
    fn the_weekend_is_a_trading_day_that_does_not_trade() {
        let es = es();
        // Friday 2026-12-11 17:00 opens Saturday's session; Sunday 17:00 opens Monday's.
        assert_eq!(seen(&es, ct(2026, 12, 11, 15, 59)), "2026-12-11 in");
        assert_eq!(seen(&es, ct(2026, 12, 11, 17, 0)), "2026-12-12 NoTrading");
        assert_eq!(seen(&es, ct(2026, 12, 12, 10, 0)), "2026-12-12 NoTrading");
        assert_eq!(seen(&es, ct(2026, 12, 13, 16, 59)), "2026-12-13 NoTrading");
        assert_eq!(seen(&es, ct(2026, 12, 13, 17, 0)), "2026-12-14 in");
    }

    #[test]
    fn a_session_within_the_day_closes_on_the_same_day() {
        let le = le();
        assert_eq!(seen(&le, ct(2026, 12, 15, 8, 29)), "2026-12-14 Closed");
        assert_eq!(seen(&le, ct(2026, 12, 14, 8, 30)), "2026-12-14 in");
        assert_eq!(seen(&le, ct(2026, 12, 14, 13, 4)), "2026-12-14 in");
        assert_eq!(seen(&le, ct(2026, 12, 14, 13, 5)), "2026-12-14 Closed");
        assert_eq!(seen(&le, ct(2026, 12, 14, 23, 0)), "2026-12-14 Closed");
        // Monday before the open belongs to Sunday's.
        assert_eq!(seen(&le, ct(2026, 12, 14, 7, 0)), "2026-12-13 NoTrading");
    }

    #[test]
    fn a_break_is_outside_and_the_rest_of_the_session_in() {
        let zs = zs();
        assert_eq!(seen(&zs, ct(2026, 12, 14, 19, 0)), "2026-12-15 in");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 7, 44)), "2026-12-15 in");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 7, 45)), "2026-12-15 Break");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 8, 29)), "2026-12-15 Break");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 8, 30)), "2026-12-15 in");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 13, 20)), "2026-12-15 Closed");
        assert_eq!(seen(&zs, ct(2026, 12, 15, 18, 59)), "2026-12-15 Closed");
    }

    #[test]
    fn a_day_opens_and_closes_where_its_session_does() {
        let day = date(2026, 12, 15);
        assert_eq!(es().open_of(day), ct(2026, 12, 14, 17, 0));
        assert_eq!(es().close_of(day), ct(2026, 12, 15, 16, 0));
        assert_eq!(le().open_of(day), ct(2026, 12, 15, 8, 30));
        assert_eq!(le().close_of(day), ct(2026, 12, 15, 13, 5));
        assert_eq!(zs().open_of(day), ct(2026, 12, 14, 19, 0));
    }

    #[test]
    fn the_breaks_split_the_session_into_spans() {
        let zs = zs();
        assert_eq!(zs.span(ct(2026, 12, 14, 19, 0)), Some(0));
        assert_eq!(zs.span(ct(2026, 12, 15, 7, 44)), Some(0));
        assert_eq!(zs.span(ct(2026, 12, 15, 8, 0)), None);
        assert_eq!(zs.span(ct(2026, 12, 15, 8, 30)), Some(1));
        assert_eq!(zs.span(ct(2026, 12, 15, 13, 20)), None);
        assert_eq!(es().span(ct(2026, 12, 15, 9, 0)), Some(0));
        assert_eq!(zs.breaks(), [(time(7, 45, 0, 0), time(8, 30, 0, 0))]);
    }

    #[test]
    fn a_span_ends_at_the_next_break_or_the_close() {
        let zs = zs();
        let ends = [
            ((2026, 12, 14, 19, 0), (2026, 12, 15, 7, 45)),
            ((2026, 12, 15, 2, 0), (2026, 12, 15, 7, 45)),
            ((2026, 12, 15, 7, 45), (2026, 12, 15, 13, 20)),
            ((2026, 12, 15, 8, 0), (2026, 12, 15, 13, 20)),
            ((2026, 12, 15, 9, 0), (2026, 12, 15, 13, 20)),
            ((2026, 12, 15, 14, 0), (2026, 12, 15, 13, 20)),
        ];
        for ((y, m, d, hh, mm), (ey, em, ed, ehh, emm)) in ends {
            assert_eq!(
                zs.span_end(ct(y, m, d, hh, mm)),
                ct(ey, em, ed, ehh, emm),
                "{hh}:{mm}"
            );
        }
        let es = es();
        assert_eq!(
            es.span_end(ct(2026, 12, 14, 18, 0)),
            ct(2026, 12, 15, 16, 0)
        );
    }

    /// A break across midnight: a session 08:00-07:00 with a break 23:00-01:00.
    #[test]
    fn a_break_may_cross_midnight() {
        let late = Session::new(chicago(), time(8, 0, 0, 0), time(7, 0, 0, 0), &WEEKDAYS)
            .unwrap()
            .with_break(time(23, 0, 0, 0), time(1, 0, 0, 0))
            .unwrap();
        assert_eq!(seen(&late, ct(2026, 12, 14, 23, 30)), "2026-12-15 Break");
        assert_eq!(seen(&late, ct(2026, 12, 15, 0, 30)), "2026-12-15 Break");
        assert_eq!(seen(&late, ct(2026, 12, 15, 1, 0)), "2026-12-15 in");
        assert_eq!(
            late.span_end(ct(2026, 12, 14, 9, 0)),
            ct(2026, 12, 14, 23, 0)
        );
    }

    /// Chicago goes to summer time at 02:00 on Sunday 2026-03-08 and back at 02:00 on Sunday
    /// 2026-11-01. ES's sessions around them are 22 and 24 hours long.
    #[test]
    fn sessions_over_a_clock_change_open_and_close_by_the_local_clock() {
        let es = es();
        let monday = date(2026, 3, 9);
        assert_eq!(es.open_of(monday).to_string(), "2026-03-08T22:00:00Z");
        assert_eq!(es.close_of(monday).to_string(), "2026-03-09T21:00:00Z");
        let friday_before = date(2026, 3, 6);
        assert_eq!(
            es.close_of(friday_before).to_string(),
            "2026-03-06T22:00:00Z"
        );
        let monday = date(2026, 11, 2);
        assert_eq!(es.open_of(monday).to_string(), "2026-11-01T23:00:00Z");
    }

    /// 02:30 doesn't exist on 2026-03-08: the moment after the jump. 01:30 happens twice on
    /// 2026-11-01: the first.
    #[test]
    fn a_skipped_local_time_is_after_the_jump_and_a_repeated_one_its_first() {
        let es = es();
        assert_eq!(
            es.local(date(2026, 3, 8), time(2, 30, 0, 0)).to_string(),
            "2026-03-08T08:30:00Z"
        );
        assert_eq!(
            es.local(date(2026, 11, 1), time(1, 30, 0, 0)).to_string(),
            "2026-11-01T06:30:00Z"
        );
    }

    /// Chicago has 01:00 to 02:00 twice on 2026-11-01. A session that closes at 01:30 closes at
    /// the first one, and one that opens then is open from the first one on.
    #[test]
    fn a_repeated_hour_does_not_reopen_or_close_a_session() {
        let first = |minute| ct(2026, 11, 1, 1, minute);
        let again = |minute| first(minute) + SignedDuration::from_hours(1);
        let every_day = [WEEKDAYS.as_slice(), &[Weekday::Saturday, Weekday::Sunday]].concat();
        let hours = |open, close| Session::new(chicago(), open, close, &every_day).unwrap();

        let closing = hours(time(20, 0, 0, 0), time(1, 30, 0, 0));
        assert_eq!(seen(&closing, first(29)), "2026-11-01 in");
        assert_eq!(seen(&closing, first(30)), "2026-11-01 Closed");
        assert_eq!(seen(&closing, again(10)), "2026-11-01 Closed");

        let opening = hours(time(1, 30, 0, 0), time(13, 0, 0, 0));
        assert_eq!(seen(&opening, first(29)), "2026-10-31 Closed");
        assert_eq!(seen(&opening, first(30)), "2026-11-01 in");
        assert_eq!(seen(&opening, again(10)), "2026-11-01 in");
    }

    #[test]
    fn a_session_that_cannot_be_is_refused() {
        let at = time(9, 0, 0, 0);
        assert_eq!(
            Session::new(chicago(), at, at, &WEEKDAYS),
            Err(SessionError::NoLength(at))
        );
        let outside = [
            (time(16, 30, 0, 0), time(16, 45, 0, 0)),
            (time(19, 0, 0, 0), time(20, 0, 0, 0)),
        ];
        for (start, end) in outside {
            assert_eq!(
                zs().with_break(start, end),
                Err(SessionError::BreakOutside { start, end })
            );
        }
        let (start, end) = (time(8, 0, 0, 0), time(9, 0, 0, 0));
        assert_eq!(
            zs().with_break(start, end),
            Err(SessionError::BreaksOverlap { start, end })
        );
        let backwards = zs().with_break(time(11, 0, 0, 0), time(10, 0, 0, 0));
        assert!(matches!(backwards, Err(SessionError::BreakOutside { .. })));
    }

    #[test]
    fn only_the_days_given_trade() {
        let sundays = Session::new(
            chicago(),
            time(17, 0, 0, 0),
            time(16, 0, 0, 0),
            &[Weekday::Sunday],
        )
        .unwrap();
        // Saturday 17:00 opens Sunday's session.
        assert!(sundays.contains(ct(2026, 12, 12, 17, 0)));
        assert!(!sundays.contains(ct(2026, 12, 14, 10, 0)));
    }
}
