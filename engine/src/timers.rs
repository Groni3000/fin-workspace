//! The timers a queue keeps until they come due.

use std::collections::BTreeMap;

use foldhash::HashMap;
use oms::protocol::Timer;

/// Pending timers, one per key, in the order they come due. Two due at the same time come in
/// the order they were started.
#[derive(Debug, Default)]
pub struct Pending {
    /// When each timer is due, and the order it was started in.
    due: HashMap<Timer, (i64, u64)>,
    /// The same, by time.
    order: BTreeMap<(i64, u64), Timer>,
    seq: u64,
}

impl Pending {
    /// `timer` comes due at `at`, instead of whenever it was due before.
    pub fn start(&mut self, timer: Timer, at: i64) {
        if let Some(old) = self.due.remove(&timer) {
            self.order.remove(&old);
        }
        let slot = (at, self.seq);
        self.seq += 1;
        self.due.insert(timer, slot);
        self.order.insert(slot, timer);
    }

    /// When the next timer is due.
    pub fn next_due(&self) -> Option<i64> {
        self.order.first_key_value().map(|(&(at, _), _)| at)
    }

    /// The next timer and when it was due, if that's no later than `now`.
    pub fn pop_due(&mut self, now: i64) -> Option<(i64, Timer)> {
        let (&(at, seq), _) = self.order.first_key_value()?;
        if at > now {
            return None;
        }
        let timer = self.order.remove(&(at, seq)).expect("just seen");
        self.due.remove(&timer);
        Some((at, timer))
    }

    /// Forgets them all.
    pub fn clear(&mut self) {
        self.due.clear();
        self.order.clear();
    }
}
