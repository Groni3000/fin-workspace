use std::time::Duration;

use foldhash::{HashMap, HashSet};

use instrid::instruments::Instrument;
use tradeprim::{Side, quantity::Quantity};

use crate::{
    EXEC_TARGET, OrderId,
    desired::Desired,
    fill::Fill,
    order::{FillOutcome, New, Order, OrderBuilder, OrderType, Working},
    portfolio::Portfolio,
    protocol::{ExecEvent, RejectReason, Request, RequestSink, Timer},
    rms::Rms,
};

/// How long an instrument waits after its first reject in a row before a new order goes out.
/// Each reject in a row doubles it, up to [`BACKOFF_MAX`].
pub const BACKOFF_FIRST: Duration = Duration::from_secs(1);
pub const BACKOFF_MAX: Duration = Duration::from_secs(60);
/// This many rejects in a row on an instrument is an error, once until an order goes through.
pub const REJECTS_IN_A_ROW: u32 = 3;

#[derive(Default, Debug)]
pub struct Oms {
    unacked: HashMap<OrderId, Order<New>>,
    working: HashMap<OrderId, Order<Working>>,
    pending_cancels: HashSet<OrderId>,
    /// Instruments with a reject in a row.
    backoff: HashMap<Instrument, Backoff>,
    /// Timers to start at the next reconcile, in the order of the rejects.
    to_start: Vec<(Instrument, Duration)>,
    /// Instruments whose market is closed.
    closed: HashSet<Instrument>,
}

/// An instrument's rejects in a row.
#[derive(Debug)]
struct Backoff {
    /// No new order until its timer comes due.
    waiting: bool,
    /// The wait after the next reject.
    next: Duration,
    /// Since the last order that went through, counted as each wait begins.
    in_a_row: u32,
}

impl Oms {
    pub fn new(
        unacked: HashMap<OrderId, Order<New>>,
        working: HashMap<OrderId, Order<Working>>,
        pending_cancels: HashSet<OrderId>,
    ) -> Self {
        Self {
            unacked,
            working,
            pending_cancels,
            backoff: HashMap::default(),
            to_start: Vec::new(),
            closed: HashSet::default(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.unacked.is_empty() && self.working.is_empty() && self.pending_cancels.is_empty()
    }

    /// Orders sent and not yet acknowledged by the executor.
    pub fn unacked(&self) -> &HashMap<OrderId, Order<New>> {
        &self.unacked
    }

    /// Orders the executor acknowledged and that are not done yet.
    pub fn working(&self) -> &HashMap<OrderId, Order<Working>> {
        &self.working
    }

    /// Applies what the executor reported about an order.
    pub fn on_exec(&mut self, event: &ExecEvent, pf: &mut Portfolio) {
        match event {
            ExecEvent::Ack(id) => {
                self.on_ack(id);
            }
            ExecEvent::Fill(f) => {
                self.on_fill(f, pf);
            }
            ExecEvent::Reject(id, reason) => {
                self.on_reject(id, reason, pf);
            }
            ExecEvent::CancelResponse(id, success) => {
                self.on_cancel_response(id, success, pf);
            }
            ExecEvent::Expired(_instrument, order_id) => self.on_expire(order_id, pf),
        }
    }

    fn on_reject(&mut self, order_id: &OrderId, reason: &RejectReason, pf: &mut Portfolio) {
        tracing::warn!(target: EXEC_TARGET, order_id = ?order_id, %reason, "reject");
        // Rejected order may be in both unacked or working.
        //
        // Just push it to the portfolio as is.
        let order = self
            .unacked
            .remove(order_id)
            .map(Order::into_working)
            .or_else(|| self.working.remove(order_id));

        match order {
            Some(o) => {
                self.pending_cancels.remove(&o.order_id());
                self.back_off(o.instrument(), reason);
                pf.push_order(o.into_rejected());
            }
            None => {
                tracing::warn!(target: EXEC_TARGET, order_id = ?order_id, "reject for unknown order")
            }
        }
    }

    /// No new order for `instrument` until its timer comes due. A reject while it already waits
    /// changes nothing: it was sent before the wait began. The [`REJECTS_IN_A_ROW`]th reject in
    /// a row is an error, for someone to look.
    fn back_off(&mut self, instrument: Instrument, reason: &RejectReason) {
        let backoff = self.backoff.entry(instrument).or_insert(Backoff {
            waiting: false,
            next: BACKOFF_FIRST,
            in_a_row: 0,
        });
        if backoff.waiting {
            return;
        }
        backoff.in_a_row += 1;
        if backoff.in_a_row == REJECTS_IN_A_ROW {
            tracing::error!(target: EXEC_TARGET, %instrument, "{REJECTS_IN_A_ROW} rejects in a row, the last: {reason}");
        }
        let wait = backoff.next;
        backoff.waiting = true;
        backoff.next = (wait * 2).min(BACKOFF_MAX);
        tracing::warn!(target: EXEC_TARGET, %instrument, "no new order for {wait:?}");
        self.to_start.push((instrument, wait));
    }

    /// The wait after a reject is over: orders for `instrument` may go out again.
    pub fn on_backoff_over(&mut self, instrument: &Instrument) {
        if let Some(backoff) = self.backoff.get_mut(instrument) {
            backoff.waiting = false;
            tracing::info!(target: EXEC_TARGET, %instrument, "orders may go out again");
        }
    }

    /// No new order for `instrument` until [`on_market_open`](Self::on_market_open). Cancels
    /// still go out, and orders already sent stay as they are.
    ///
    /// Every market is open until said otherwise.
    pub fn on_market_closed(&mut self, instrument: &Instrument) {
        if self.closed.insert(*instrument) {
            tracing::info!(target: EXEC_TARGET, %instrument, "market closed: no new orders");
        }
    }

    /// Orders for `instrument` may go out again: at the next reconcile, if they are still
    /// wanted then.
    pub fn on_market_open(&mut self, instrument: &Instrument) {
        if self.closed.remove(instrument) {
            tracing::info!(target: EXEC_TARGET, %instrument, "market open: orders may go out");
        }
    }

    /// An order for `instrument` went through: the next reject waits [`BACKOFF_FIRST`] again,
    /// and is the first in a row.
    fn went_through(&mut self, instrument: Instrument) {
        if let Some(backoff) = self.backoff.get_mut(&instrument) {
            backoff.next = BACKOFF_FIRST;
            backoff.in_a_row = 0;
        }
    }

    /// Waiting after a reject, or for the market to open: no new order goes out.
    fn waiting(&self, instrument: &Instrument) -> bool {
        self.closed.contains(instrument)
            || self
                .backoff
                .get(instrument)
                .is_some_and(|backoff| backoff.waiting)
    }

    /// remove from unacked and insert into working, converting state to `Working`
    fn on_ack(&mut self, order_id: &OrderId) {
        if let Some(order) = self.unacked.remove(order_id) {
            tracing::info!(target: EXEC_TARGET, order_id = ?order_id, side = ?order.side(), qty = %order.quantity().qty(), "ack");
            self.went_through(order.instrument());
            self.working.insert(*order_id, order.into_working());
        } else {
            // There may be case where Ack arrives after Fill (which means order can be in working).
            if !self.working.contains_key(order_id) {
                tracing::warn!(target: EXEC_TARGET, order_id = ?order_id, "ack for unknown order");
            }
        }
    }

    fn on_fill(&mut self, fill: &Fill, pf: &mut Portfolio) {
        // regardless - push fill - it's reported by executor => it's real
        pf.push_fill(*fill);
        self.went_through(fill.instrument());
        tracing::info!(target: EXEC_TARGET,
            order_id = ?fill.order_id(),
            instrument = %fill.instrument(),
            side = ?fill.side(),
            qty = %fill.quantity().qty(),
            price = %fill.price(),
            position = %pf.position(&fill.instrument()),
            "fill"
        );
        let order = self.working.remove(&fill.order_id()).or_else(|| {
            self.unacked
                .remove(&fill.order_id())
                .map(|o| o.into_working())
        });

        match order {
            Some(working_order) => match working_order.apply_fill(fill) {
                FillOutcome::Filled(terminated) => {
                    // push to portfolio
                    pf.push_order(terminated);
                    self.pending_cancels.remove(&fill.order_id());
                }
                FillOutcome::Partial(working) => {
                    // return order to working
                    self.working.insert(fill.order_id(), working);
                }
                FillOutcome::Overfill(terminated, excess) => {
                    // Order is terminated: it can never fill again. The excess is already in `pf`.
                    tracing::error!(target: EXEC_TARGET, order_id = ?fill.order_id(), excess = %excess.qty(), "overfill");
                    pf.push_order(terminated);
                    self.pending_cancels.remove(&fill.order_id());
                }
            },
            // Position still moved, we just have no order to attribute it to.
            None => {
                tracing::warn!(target: EXEC_TARGET, order_id = ?fill.order_id(), "fill for unknown order")
            }
        }
    }

    /// Remove expired order from every map and push it to the portfolio in terminated state.
    fn on_expire(&mut self, order_id: &OrderId, pf: &mut Portfolio) {
        // First of all - delete from cancels - it's already cancelled by venue
        self.pending_cancels.remove(order_id);

        // most likely it's in working
        if let Some(order) = self.working.remove(order_id) {
            tracing::info!(target: EXEC_TARGET, order_id = ?order_id, "expired");
            pf.push_order(order.into_expired());
            return;
        };
        if let Some(order) = self.unacked.remove(order_id) {
            tracing::info!(target: EXEC_TARGET, order_id = ?order_id, "expired");
            pf.push_order(order.into_working().into_expired());
        }
    }

    /// Sends desired not-market orders to the OMS and Executor.
    fn send_desired_orders<S: RequestSink, R: Rms>(
        &mut self,
        desired: &HashMap<Instrument, Desired>,
        pf: &Portfolio,
        rms: &R,
        sink: &mut S,
    ) {
        for instrument_desired in desired.values() {
            for order in instrument_desired.des_ords().iter() {
                let order = *order;
                let id = &order.order_id();

                if pf.orders_idx().contains_key(id) {
                    tracing::error!(target: EXEC_TARGET, order_id = ?id, "desired order already terminated — strategy failed to clear it");
                    continue;
                }

                if self.unacked.contains_key(id)
                    || self.working.contains_key(id)
                    || self.waiting(&order.instrument())
                {
                    continue;
                }
                if !rms.approve_order(&order, pf) {
                    continue;
                }

                tracing::info!(target: EXEC_TARGET, order_id = ?id, side = ?order.side(), qty = %order.quantity().qty(), "send desired order");
                self.unacked.insert(*id, order); // Add to OMS state
                sink.submit(Request::SendOrder(order)); // OMS -> Executor
            }
        }
    }

    /// Sends market orders.
    ///
    /// Must be called the last:
    ///     **all manipulations with desired state and OMS state must be done before this.**
    fn send_market_orders<S: RequestSink, R: Rms>(
        &mut self,
        desired: &HashMap<Instrument, Desired>,
        pf: &Portfolio,
        rms: &R,
        sink: &mut S,
    ) {
        for (instr, want) in desired {
            if self.waiting(instr) {
                continue;
            }
            let dp_raw = rms.clamp_position(instr, *want.dp(), pf);
            let rp_raw = pf.position(instr);

            let dp = dp_raw.as_i64();
            let mkt_wo_l_q = self
                .unacked
                .values()
                .filter(|o| &o.instrument() == instr && o.order_type() == &OrderType::Market)
                .map(|o| o.side().as_i64() * o.quantity().value() as i64)
                .sum::<i64>()
                + self
                    .working
                    .values()
                    .filter(|o| &o.instrument() == instr && o.order_type() == &OrderType::Market)
                    .map(|o| o.side().as_i64() * o.state().leaves().value() as i64)
                    .sum::<i64>();
            let rp = rp_raw.as_i64();

            let m = dp - (mkt_wo_l_q + rp);
            // let _ = dbg!(dp, mkt_wo_l_q, rp, m);
            // skip case
            if m == 0 {
                continue;
            }

            let side = if m > 0 { Side::Buy } else { Side::Sell };
            let order = OrderBuilder::new(
                *instr,
                side,
                Quantity::new(m.unsigned_abs())
                    .expect("quantity overflow")
                    .non_zero()
                    .unwrap(),
            )
            .verify()
            .unwrap()
            .build();

            if !rms.approve_order(&order, pf) {
                continue;
            }

            tracing::info!(target: EXEC_TARGET,
                order_id = ?order.order_id(),
                instrument = %instr,
                side = ?side,
                qty = %order.quantity().qty(),
                want = %Quantity::display_raw(want.dp().as_i64()),
                dp = %Quantity::display_raw(dp),
                rp = %Quantity::display_raw(rp),
                m = %Quantity::display_raw(m),
                "send market order"
            );
            self.unacked.insert(order.order_id(), order);
            sink.submit(Request::SendOrder(order)); // OMS -> Executor
        }
    }

    /// Compare desired state to actual state and send orders to close the gap.
    pub fn reconcile<S: RequestSink, R: Rms>(
        &mut self,
        desired: &HashMap<Instrument, Desired>,
        pf: &Portfolio,
        rms: &R,
        sink: &mut S,
    ) {
        for (instrument, wait) in self.to_start.drain(..) {
            sink.submit(Request::StartTimer(Timer::Backoff(instrument), wait));
        }
        if !rms.trading_allowed(pf) {
            return;
        }
        self.cancel_undesired(desired, sink);
        self.send_desired_orders(desired, pf, rms, sink);

        // MUST BE CALLED LAST
        self.send_market_orders(desired, pf, rms, sink);
    }

    fn cancel_undesired<S: RequestSink>(
        &mut self,
        desired: &HashMap<Instrument, Desired>,
        sink: &mut S,
    ) {
        // all desired orders
        let wanted: HashSet<OrderId> = desired
            .values()
            .flat_map(|d| d.des_ords().iter().map(|o| o.order_id()))
            .collect();

        // all unack+working (order_id, instrument, orders)
        let live = self
            .unacked
            .values()
            .map(|o| (o.order_id(), o.instrument(), *o.order_type()))
            .chain(
                self.working
                    .values()
                    .map(|o| (o.order_id(), o.instrument(), *o.order_type())),
            );

        for (id, instr, ty) in live {
            // Market orders are never desired. Skip or we cancel them.
            if ty == OrderType::Market || wanted.contains(&id) || !self.pending_cancels.insert(id) {
                continue;
            }
            tracing::info!(target: EXEC_TARGET, order_id = ?id, instrument = %instr, "send cancel");
            sink.submit(Request::CancelOrder(instr, id));
        }
    }

    fn on_cancel_response(&mut self, id: &OrderId, success: &bool, pf: &mut Portfolio) {
        if !self.pending_cancels.contains(id) {
            tracing::warn!(target: EXEC_TARGET, id=?id, succ=?success, "cancel response not found in pending cancels");
            return;
        };

        if !success {
            // Forget the cancel: the next reconcile sends another one if the strategy
            // still doesn't want the order.
            // If it was too late, the order's fill clears it.
            self.pending_cancels.remove(id);
            tracing::warn!(target: EXEC_TARGET, id=?id, "cancel refused, retrying while the order is live");
            return;
        }

        // We have already checked that it's there and cancel is successful
        let _ = self.pending_cancels.remove(id);

        // Now we need to get rid of that order in unacked or working
        let order = self
            .unacked
            .remove(id)
            .map(Order::into_working)
            // If order was in working
            .or_else(|| self.working.remove(id));

        match order {
            Some(working) => {
                tracing::info!(target: EXEC_TARGET, order_id = ?id, "cancelled");
                pf.push_order(working.into_cancelled());
            }
            None => {
                tracing::warn!(target: EXEC_TARGET, id=?id, "could not find order for a successful cancel");
            }
        }
    }
}

#[cfg(test)]
mod tests;
