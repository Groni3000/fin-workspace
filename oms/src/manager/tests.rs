use foldhash::{HashMap, HashSet};

use crate::{
    fill::Fill,
    manager::Oms,
    order::{New, Order, OrderBuilder, OrderType, Working},
    portfolio::Portfolio,
    protocol::{Request, RequestSink},
};
use instrid::{
    asset::{Asset, AssetClass},
    instruments::{Instrument, Stock},
    mic::Mic,
};
use jiff::Timestamp;
use tradeprim::{
    Side, currency::Currency, position::NonZeroQuantity, price::Price, quantity::Quantity,
};

/// Records every sent request.
#[derive(Default)]
struct TestSink {
    sent: Vec<Request>,
}

impl TestSink {
    fn new() -> Self {
        Self { sent: Vec::new() }
    }
}

impl RequestSink for TestSink {
    fn submit(&mut self, req: Request) {
        self.sent.push(req);
    }
}

fn spy() -> Instrument {
    Instrument::Stock(Stock::new(
        Asset::new("SPY", AssetClass::Equity).expect("SPY is a valid asset name"),
        Asset::new("USD", AssetClass::Currency).expect("USD is a valid asset name"),
        Mic::arcx(),
        Currency::usd().into(),
    ))
}

fn qty(q: &str) -> Quantity {
    Quantity::from_str_unchecked(q)
}

fn nz_qty(q: &str) -> NonZeroQuantity {
    qty(q).non_zero().expect("This should be ok")
}

fn px(p: &str) -> Price {
    Price::from_str_unchecked(p)
}

fn build_lmt(instrument: Instrument, qty: NonZeroQuantity, px: Price, side: Side) -> Order<New> {
    OrderBuilder::new(instrument, side, qty)
        .with_order_type(OrderType::Limit(px))
        .verify()
        .expect("Limit order with all other default values must be ok to build")
        .build()
}

fn build_mkt(instrument: Instrument, qty: NonZeroQuantity, side: Side) -> Order<New> {
    OrderBuilder::new(instrument, side, qty)
        .verify()
        .expect("Limit order with all other default values must be ok to build")
        .build()
}

fn setup() -> (Oms, Portfolio, TestSink) {
    (
        Oms::new(HashMap::default(), HashMap::default(), HashSet::default()),
        Portfolio::new(),
        TestSink::new(),
    )
}

fn part_eq<T>(order_1: &Order<T>, order_2: &Order<T>) -> bool {
    order_1.instrument() == order_2.instrument()
        && order_1.order_type() == order_2.order_type()
        && order_1.side() == order_2.side()
        && order_1.quantity() == order_2.quantity()
        && order_1.time_in_force() == order_2.time_in_force()
}

fn build_fill(order: &Order<Working>, q: NonZeroQuantity, px: Price) -> Fill {
    Fill::new(
        order.order_id(),
        Timestamp::UNIX_EPOCH,
        order.instrument(),
        order.side(),
        q,
        px,
    )
}

fn check_oms_state(
    oms: &Oms,
    expected_unacked: usize,
    expected_working: usize,
    expected_pending_cancels: usize,
) {
    assert_eq!(oms.unacked.len(), expected_unacked, "oms:\n{:#?}", oms);
    assert_eq!(oms.working.len(), expected_working, "oms:\n{:#?}", oms);
    assert_eq!(
        oms.pending_cancels.len(),
        expected_pending_cancels,
        "oms:\n{:#?}",
        oms
    );
}

mod reconcile {
    use foldhash::HashMap;

    use crate::{
        desired::Desired,
        manager::BACKOFF_FIRST,
        manager::tests::{build_lmt, check_oms_state, qty},
        order::{OrderType, TerminationReason},
        protocol::{ExecEvent, RejectReason, Request, Timer},
        rms::NaiveRms,
    };
    use tradeprim::{Side, position::Position, quantity::Quantity};

    use super::{build_fill, build_mkt, nz_qty, part_eq, px, setup, spy};
    use std::assert_matches;

    /// Desired = zero, working = zero, real = zero
    ///
    /// Expected: no market order qty to be sent.
    #[test]
    fn simple_flat() {
        let (mut oms, portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let desired = HashMap::from_iter([(instrument, Desired::new())]);

        oms.reconcile(&desired, &portfolio, &rms, &mut sink);

        assert!(sink.sent.is_empty());
    }

    /// Send market, partial fill, no new orders expected, final fill, oms transferred order to portfolio.
    ///
    /// Real oms, portfolio, naive rms, part of strategy (most likely future trait)
    ///
    /// Test sink.
    #[test]
    fn send_market_full_lifetime() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        // Desire a position
        let q = nz_qty("16");
        let side = Side::Buy;
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_position(Position::Long(q));

        oms.reconcile(&desired, &portfolio, &rms, &mut sink);

        assert_eq!(sink.sent.len(), 1, "{:?}", sink.sent);
        let expected = build_mkt(instrument, q, side);
        assert_matches!(sink.sent[0], Request::SendOrder(order) if part_eq(&order, &expected));

        let order_new = match sink.sent[0] {
            Request::SendOrder(o) => o,
            _ => unreachable!(),
        };
        let id = order_new.order_id();
        // Let's write a "normal" workflow
        // 1. Assert oms state
        check_oms_state(&oms, 1, 0, 0);
        // 2. Imagine some other event arrived, state should not change
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 0, 0);

        // 3. Ack arrived
        let ack_event = ExecEvent::Ack(id);
        oms.on_exec(&ack_event, &mut portfolio);
        // on_exec shoud move order to working, removing from unacked
        check_oms_state(&oms, 0, 1, 0);

        // 4. Partial fill arrived
        let fill_q = nz_qty("10");
        let fill_px = px("100");
        let fill = build_fill(&order_new.into_working(), fill_q, fill_px);
        let fill_event = ExecEvent::Fill(fill);
        oms.on_exec(&fill_event, &mut portfolio);

        // oms should have pushed fill into the portfolio
        assert!(
            portfolio.position(&instrument) == fill.as_position(),
            "{}",
            portfolio.position(&instrument)
        );
        // partial fill should not change the state: order is still in working
        check_oms_state(&oms, 0, 1, 0);
        assert_eq!(
            oms.working[&id].state().leaves(),
            qty("6"),
            "oms:\n{:#?}",
            oms
        );

        // should be no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);

        // No new orders were send
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        // reconcile should not change the state: order is still in working
        check_oms_state(&oms, 0, 1, 0);

        // 5. Full fill arrives
        let fill_q = nz_qty("6");
        let fill_px = px("100");
        let fill = build_fill(&order_new.into_working(), fill_q, fill_px);
        let fill_event = ExecEvent::Fill(fill);
        oms.on_exec(&fill_event, &mut portfolio);

        // Final asserts: oms should be empty, portfolio should have all fills and a terminated order
        check_oms_state(&oms, 0, 0, 0);
        assert!(
            portfolio.position(&instrument)
                == match order_new.side() {
                    Side::Buy => Position::Long(order_new.quantity()),
                    Side::Sell => Position::Short(order_new.quantity()),
                },
            "{}",
            portfolio.position(&instrument)
        );
        assert!(portfolio.fills().len() == 2, "{:#?}", portfolio);
        assert!(portfolio.orders().len() == 1, "{:#?}", portfolio);
        assert!(
            portfolio.orders_idx().get(&order_new.order_id()) == Some(&0_usize),
            "{:#?}",
            portfolio
        );
        assert!(
            portfolio.orders()[0].state().leaves() == Quantity::ZERO,
            "{:#?}",
            portfolio
        );
        assert!(
            portfolio.orders()[0].state().reason() == TerminationReason::Filled,
            "{:#?}",
            portfolio
        );
    }

    /// Both order types at once: a desired position of 16 (sent as a market order) and a
    /// desired buy limit for 2. Each gets a partial fill, then a full one, and no new orders are
    /// sent along the way. The strategy moves `dp` by every limit fill and drops the limit once
    /// it's filled. Both orders end in the portfolio as `Filled`.
    ///
    /// Real oms, portfolio, naive rms, part of strategy (most likely future trait)
    ///
    /// Test sink.
    #[test]
    fn mkt_and_lmt_full_lifetime() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        // Desire a position
        let q = nz_qty("16");
        let side = Side::Buy;
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_position(Position::Long(q));
        let (lmt_q, lmt_s, lmt_p) = (nz_qty("2"), Side::Buy, px("101"));
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![build_lmt(instrument, lmt_q, lmt_p, lmt_s)]);

        oms.reconcile(&desired, &portfolio, &rms, &mut sink);

        assert_eq!(sink.sent.len(), 2, "{:?}", sink.sent);
        let expected_lmt = build_lmt(instrument, lmt_q, lmt_p, lmt_s);
        assert_matches!(sink.sent[0], Request::SendOrder(order) if part_eq(&order, &expected_lmt) && order.state() == expected_lmt.state());
        let expected_mkt = build_mkt(instrument, q, side);
        assert_matches!(sink.sent[1], Request::SendOrder(order) if part_eq(&order, &expected_mkt));

        // mkt id
        let mkt_order_new = match sink.sent[1] {
            Request::SendOrder(o) => o,
            _ => unreachable!(),
        };
        let id_mkt = mkt_order_new.order_id();
        // lmt id
        let lmt_order_new = match sink.sent[0] {
            Request::SendOrder(o) => o,
            _ => unreachable!(),
        };
        let id_lmt = lmt_order_new.order_id();
        assert_ne!(id_mkt, id_lmt);
        assert_eq!(mkt_order_new.order_type(), &OrderType::Market);
        assert_eq!(lmt_order_new.order_type(), &OrderType::Limit(lmt_p));

        // Let's write a "normal" workflow
        // 1. Assert oms state
        check_oms_state(&oms, 2, 0, 0);
        // 2. Imagine some other event arrived, state should not change
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 2, 0, 0);

        // 3. Ack arrived
        let ack_event = ExecEvent::Ack(id_mkt);
        oms.on_exec(&ack_event, &mut portfolio);
        // on_exec shoud move order to working, removing from unacked
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 1, 0);

        // 4. Partial MKT fill arrived
        let fill_q = nz_qty("10");
        let fill_px = px("100");
        let fill = build_fill(&mkt_order_new.into_working(), fill_q, fill_px);
        let fill_event = ExecEvent::Fill(fill);
        // on_exec shoud have change leaves of mkt order and mutate position in Portfolio
        oms.on_exec(&fill_event, &mut portfolio);
        // reconcile should be no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 1, 0);

        // oms should have pushed fill into the portfolio
        assert!(
            portfolio.position(&instrument) == fill.as_position(),
            "{}",
            portfolio.position(&instrument)
        );
        assert_eq!(
            oms.working[&id_mkt].state().leaves(),
            qty("6"),
            "oms:\n{:#?}",
            oms
        );

        // 5. Ack of LMT arrived
        let ack_event = ExecEvent::Ack(id_lmt);
        // on_exec moves lmt order to working
        oms.on_exec(&ack_event, &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 2, 0);

        // 6. Partial LMT Fill arrived
        let fill_lmt_q = nz_qty("1");
        let fill_lmt_px = px("101");
        let fill_lmt = build_fill(&lmt_order_new.into_working(), fill_lmt_q, fill_lmt_px);
        let fill_lmt_event = ExecEvent::Fill(fill_lmt);
        // on_exec mutates `leaves` of lmt order
        oms.on_exec(&fill_lmt_event, &mut portfolio);
        // `Strategy` should change desired position for lmt partial fill before `oms.reconcile`
        desired
            .entry(instrument)
            .and_modify(|p| *p.dp_mut() += fill_lmt.as_position());
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 2, 0);

        // oms should have pushed fill into the portfolio
        assert!(portfolio.fills().len() == 2, "{:#?}", portfolio);
        assert!(
            portfolio.position(&instrument)
                == (fill.as_position() + fill_lmt.as_position()).expect("correct Add"),
            "{:#?}",
            portfolio.position(&instrument)
        );
        let last_known_pf_position = portfolio.position(&instrument);

        // leaves for MKT order is not changed
        assert_eq!(
            oms.working[&id_mkt].state().leaves(),
            qty("6"),
            "oms:\n{:#?}",
            oms
        );
        // leaves for LMT order is changed
        assert_eq!(
            oms.working[&id_lmt].state().leaves(),
            qty("1"),
            "oms:\n{:#?}",
            oms
        );
        // 7. Full LMT fill arrives
        let fill_lmt_q = nz_qty("1");
        let fill_lmt_px = px("101");
        let fill_lmt = build_fill(&lmt_order_new.into_working(), fill_lmt_q, fill_lmt_px);
        let fill_lmt_event = ExecEvent::Fill(fill_lmt);
        // on_exec should remove LMT order to portfolio in terminated state
        oms.on_exec(&fill_lmt_event, &mut portfolio);
        // `Strategy` should change desired position for lmt partial fill before `oms.reconcile`
        desired
            .entry(instrument)
            .and_modify(|p| *p.dp_mut() += fill_lmt.as_position());
        // `Strategy` should remove desired order from self.desired_orders on full fill.
        desired
            .entry(instrument)
            .and_modify(|e| e.remove_order(id_lmt));
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // oms should have pushed fill into the portfolio
        assert!(portfolio.fills().len() == 3, "{:#?}", portfolio);
        assert!(
            portfolio.position(&instrument)
                == (last_known_pf_position + fill_lmt.as_position()).expect("correct Add"),
            "{:#?}",
            portfolio.position(&instrument)
        );
        let last_known_pf_position = portfolio.position(&instrument);

        // leaves for MKT order is not changed
        assert_eq!(
            oms.working[&id_mkt].state().leaves(),
            qty("6"),
            "oms:\n{:#?}",
            oms
        );
        assert_eq!(portfolio.orders().len(), 1, "{:?}", portfolio);
        let lmt_terminated = portfolio
            .orders()
            .get(
                *portfolio
                    .orders_idx()
                    .get(&id_lmt)
                    .expect("lmt order should be terminated"),
            )
            .expect("order should be found");
        assert_eq!(
            lmt_terminated.state().leaves(),
            Quantity::ZERO,
            "{:?}",
            portfolio
        );
        assert_eq!(
            lmt_terminated.state().reason(),
            TerminationReason::Filled,
            "{:?}",
            portfolio
        );

        // 8. Full MKT fill arrives
        let fill_q = nz_qty("6");
        let fill_px = px("100");
        let fill = build_fill(&mkt_order_new.into_working(), fill_q, fill_px);
        let fill_event = ExecEvent::Fill(fill);
        // on_exec should remove MKT order to portfolio in terminated state
        oms.on_exec(&fill_event, &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);

        // oms should have pushed fill into the portfolio
        assert!(portfolio.fills().len() == 4, "{:#?}", portfolio);
        assert!(
            portfolio.position(&instrument)
                == (last_known_pf_position + fill.as_position()).expect("correct Add"),
            "{:#?}",
            portfolio.position(&instrument)
        );

        assert_eq!(portfolio.orders().len(), 2, "{:?}", portfolio);
        let mkt_terminated = portfolio
            .orders()
            .get(
                *portfolio
                    .orders_idx()
                    .get(&id_mkt)
                    .expect("mkt order should be terminated"),
            )
            .expect("order should be found");
        assert_eq!(
            mkt_terminated.state().leaves(),
            Quantity::ZERO,
            "{:?}",
            portfolio
        );
        assert_eq!(
            mkt_terminated.state().reason(),
            TerminationReason::Filled,
            "{:?}",
            portfolio
        );
    }

    /// Desired order acked, then dropped by the strategy.
    ///
    /// Expected: one cancel regardless of how many reconciles run, order stays live until the
    /// venue confirms, terminates as `Cancel` with the whole quantity still outstanding.
    #[test]
    fn cancel_acked_desired_order() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        let (lmt_q, lmt_s, lmt_p) = (nz_qty("2"), Side::Buy, px("101"));
        let lmt = build_lmt(instrument, lmt_q, lmt_p, lmt_s);
        let id_lmt = lmt.order_id();
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![lmt]);

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        assert_matches!(sink.sent[0], Request::SendOrder(order) if part_eq(&order, &lmt));
        check_oms_state(&oms, 1, 0, 0);

        // 2. Ack arrived
        oms.on_exec(&ExecEvent::Ack(id_lmt), &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // 3. `Strategy` no longer wants the order
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .remove_order(id_lmt);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        assert_matches!(sink.sent[1], Request::CancelOrder(instr, id) if instr == instrument && id == id_lmt);
        // order is live until the venue confirms
        check_oms_state(&oms, 0, 1, 1);

        // 4. Further reconciles must not re-request the cancel
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 1);

        // 5. Venue confirms the cancel
        oms.on_exec(&ExecEvent::CancelResponse(id_lmt, true), &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);

        assert!(portfolio.fills().is_empty(), "{:#?}", portfolio);
        assert_eq!(portfolio.orders().len(), 1, "{:#?}", portfolio);
        let cancelled = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_lmt)
            .expect("cancelled order should be indexed")];
        assert_eq!(
            cancelled.state().reason(),
            TerminationReason::Cancel,
            "{:#?}",
            portfolio
        );
        // nothing filled, so the whole quantity is still outstanding
        assert_eq!(cancelled.state().leaves(), lmt_q.qty(), "{:#?}", portfolio);
    }

    /// Venue rejects a desired order before it is acked.
    ///
    /// Expected: order terminates as `Reject` with full leaves, and the reconcile that follows
    /// does not resend it even though the strategy still desires it.
    #[test]
    fn reject_unacked_desired_order() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        let (lmt_q, lmt_s, lmt_p) = (nz_qty("2"), Side::Buy, px("101"));
        let lmt = build_lmt(instrument, lmt_q, lmt_p, lmt_s);
        let id_lmt = lmt.order_id();
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![lmt]);

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 0, 0);

        // 2. Reject arrives before any ack, `Strategy` has not dropped the order yet
        oms.on_exec(
            &ExecEvent::Reject(
                id_lmt,
                RejectReason::Venue(
                    "Trading during non-RTH is not allowed for this order type".into(),
                ),
            ),
            &mut portfolio,
        );
        // The wait after the reject starts; once it's over, a terminated id is still never resent.
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_matches!(sink.sent[1], Request::StartTimer(Timer::Backoff(i), wait) if i == instrument && wait == BACKOFF_FIRST);
        oms.on_backoff_over(&instrument);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);

        assert!(portfolio.fills().is_empty(), "{:#?}", portfolio);
        assert_eq!(portfolio.orders().len(), 1, "{:#?}", portfolio);
        let rejected = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_lmt)
            .expect("rejected order should be indexed")];
        assert_eq!(
            rejected.state().reason(),
            TerminationReason::Reject,
            "{:#?}",
            portfolio
        );
        assert_eq!(rejected.state().leaves(), lmt_q.qty(), "{:#?}", portfolio);

        // 3. `Strategy` drops it and nothing else happens
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .remove_order(id_lmt);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);
    }

    /// Venue reports a fill larger than the order.
    ///
    /// Expected: the whole reported quantity moves the position, the order terminates as
    /// `Overfilled`, and a strategy that self-corrects `dp` by the *fill* leaves nothing to do.
    ///
    /// TLDR:
    ///
    ///  Only Strategy decides how to act on overfill of desired order.
    ///  For example, the standard action, as in this test: accept it (with a warning in a log).
    ///  Or, it can look that there was an overfill and correct desired position by CORRECT amount
    ///  and Oms will correct position by Market order.
    #[test]
    fn overfill_of_desired_order() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        let (lmt_q, lmt_s, lmt_p) = (nz_qty("2"), Side::Buy, px("101"));
        let lmt = build_lmt(instrument, lmt_q, lmt_p, lmt_s);
        let id_lmt = lmt.order_id();
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![lmt]);

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 0, 0);

        // 2. Ack arrived
        oms.on_exec(&ExecEvent::Ack(id_lmt), &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // 3. Build a fill for larger quantity
        let fill = build_fill(&lmt.into_working(), nz_qty("3"), lmt_p);
        // Oms reacts to it
        oms.on_exec(&ExecEvent::Fill(fill), &mut portfolio);
        // Assume that `Strategy` policy is: correct `dp` by what actually filled, not by the order quantity
        let d = desired
            .get_mut(&instrument)
            .expect("should have instrument");
        *d.dp_mut() += fill.as_position();
        d.remove_order(id_lmt);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        // nothing can fill again, so the order leaves `working`
        check_oms_state(&oms, 0, 0, 0);

        // !!!That overfill is in real position!!!
        assert_eq!(portfolio.fills().len(), 1, "{:#?}", portfolio);
        assert_eq!(
            portfolio.position(&instrument),
            fill.as_position(),
            "{:#?}",
            portfolio.position(&instrument)
        );
        assert_eq!(portfolio.orders().len(), 1, "{:#?}", portfolio);
        let overfilled = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_lmt)
            .expect("overfilled order should be indexed")];
        assert_eq!(
            overfilled.state().reason(),
            TerminationReason::Overfilled,
            "{:#?}",
            portfolio
        );
        assert_eq!(
            overfilled.state().leaves(),
            Quantity::ZERO,
            "{:#?}",
            portfolio
        );
    }

    /// Venue overfills the market order the OMS sent for `dp`.
    ///
    /// Expected: no strategy action at all - the next reconcile sees
    /// `rp` past it and files the opposite market order for the excess.
    #[test]
    fn overfill_of_desired_position_self_corrects() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        // Desire a position
        let q = nz_qty("16");
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_position(Position::Long(q));

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        assert_matches!(sink.sent[0], Request::SendOrder(order) if part_eq(&order, &build_mkt(instrument, q, Side::Buy)));
        check_oms_state(&oms, 1, 0, 0);

        let mkt_order_new = match sink.sent[0] {
            Request::SendOrder(o) => o,
            _ => unreachable!(),
        };
        let id_mkt = mkt_order_new.order_id();

        // 2. Ack arrived
        oms.on_exec(&ExecEvent::Ack(id_mkt), &mut portfolio);
        // reconcile is no-op
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // 3. Eighteen fill against an order for sixteen
        let fill = build_fill(&mkt_order_new.into_working(), nz_qty("18"), px("100"));
        oms.on_exec(&ExecEvent::Fill(fill), &mut portfolio);
        // `Strategy` does nothing: a market order never moved `dp`. So `dp` is still 16 while
        // the portfolio holds 18, and this reconcile self-corrects with a market sell for 2.
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);

        // m = 16 - (0 + 18) = -2
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        let expected_correction = build_mkt(instrument, nz_qty("2"), Side::Sell);
        assert_matches!(sink.sent[1], Request::SendOrder(order) if part_eq(&order, &expected_correction));
        // overfilled order is gone, correction is unacked
        check_oms_state(&oms, 1, 0, 0);

        assert_eq!(portfolio.fills().len(), 1, "{:#?}", portfolio);
        assert_eq!(
            portfolio.position(&instrument),
            fill.as_position(),
            "{:#?}",
            portfolio.position(&instrument)
        );
        assert_eq!(portfolio.orders().len(), 1, "{:#?}", portfolio);
        let overfilled = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_mkt)
            .expect("order should be in terminated")];
        assert_eq!(
            overfilled.state().reason(),
            TerminationReason::Overfilled,
            "{:#?}",
            portfolio
        );
        assert_eq!(
            overfilled.state().leaves(),
            Quantity::ZERO,
            "{:#?}",
            portfolio
        );

        let correction_new = match sink.sent[1] {
            Request::SendOrder(o) => o,
            _ => unreachable!(),
        };
        let id_correction = correction_new.order_id();

        // 4. Ack of the correction arrived
        oms.on_exec(&ExecEvent::Ack(id_correction), &mut portfolio);
        // in-flight correction must not be sent twice: m = 16 - (-2 + 18) = 0
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // 5. Correction fills
        let fill_correction = build_fill(&correction_new.into_working(), nz_qty("2"), px("100"));
        oms.on_exec(&ExecEvent::Fill(fill_correction), &mut portfolio);
        // reconcile is no-op: rp is back on dp
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);

        assert_eq!(portfolio.fills().len(), 2, "{:#?}", portfolio);
        assert_eq!(
            portfolio.position(&instrument),
            Position::Long(q),
            "{:#?}",
            portfolio.position(&instrument)
        );
        assert_eq!(portfolio.orders().len(), 2, "{:#?}", portfolio);
        let corrected = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_correction)
            .expect("correction order should be indexed")];
        assert_eq!(
            corrected.state().reason(),
            TerminationReason::Filled,
            "{:#?}",
            portfolio
        );
    }

    /// The venue refuses the cancel as too late: the order filled first, and the refusal reaches
    /// us before the fill.
    ///
    /// Expected: the refused cancel is retried while the order is live. The fill then ends the
    /// order as `Filled`, and because the strategy still wants to be flat, the OMS sells the fill
    /// back at market.
    #[test]
    fn cancel_refused_because_the_order_was_already_filling() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        let q = nz_qty("2");
        let lmt = build_lmt(instrument, q, px("101"), Side::Buy);
        let id_lmt = lmt.order_id();
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![lmt]);

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 0, 0);

        // 2. Ack arrived
        oms.on_exec(&ExecEvent::Ack(id_lmt), &mut portfolio);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 1, 0);

        // 3. `Strategy` drops the order
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .remove_order(id_lmt);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        assert_matches!(sink.sent[1], Request::CancelOrder(instr, id) if instrument == instr && id == id_lmt);
        check_oms_state(&oms, 0, 1, 1);

        // 4. Refused. The order is still on our books, so the next reconcile asks again, once.
        oms.on_exec(&ExecEvent::CancelResponse(id_lmt, false), &mut portfolio);
        check_oms_state(&oms, 0, 1, 0);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 3, "{:#?}", sink.sent);
        assert_matches!(sink.sent[2], Request::CancelOrder(instr, id) if instrument == instr && id == id_lmt);
        check_oms_state(&oms, 0, 1, 1);

        // 5. The fill arrives. The strategy still wants to be flat: sell 2 at market.
        let fill = build_fill(&lmt.into_working(), q, px("101"));
        oms.on_exec(&ExecEvent::Fill(fill), &mut portfolio);
        check_oms_state(&oms, 0, 0, 0);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 4, "{:#?}", sink.sent);
        let mkt = match &sink.sent[3] {
            Request::SendOrder(order) => *order,
            other => panic!("expected the market sell, got {other:?}"),
        };
        assert!(
            part_eq(&mkt, &build_mkt(instrument, q, Side::Sell)),
            "{mkt:#?}"
        );
        check_oms_state(&oms, 1, 0, 0);

        // 6. The retried cancel is refused too: nothing left to cancel, nothing changes
        oms.on_exec(&ExecEvent::CancelResponse(id_lmt, false), &mut portfolio);
        check_oms_state(&oms, 1, 0, 0);

        // 7. The market sell is acked and filled: flat again, nothing more to send
        oms.on_exec(&ExecEvent::Ack(mkt.order_id()), &mut portfolio);
        let sell = build_fill(&mkt.into_working(), q, px("100"));
        oms.on_exec(&ExecEvent::Fill(sell), &mut portfolio);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 4, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);
        assert_eq!(
            portfolio.position(&instrument),
            Position::Flat,
            "{:#?}",
            portfolio
        );

        assert_eq!(portfolio.fills().len(), 2, "{:#?}", portfolio);
        assert_eq!(portfolio.orders().len(), 2, "{:#?}", portfolio);
        for id in [id_lmt, mkt.order_id()] {
            let order = &portfolio.orders()[*portfolio
                .orders_idx()
                .get(&id)
                .expect("finished order should be indexed")];
            // the cancel lost the race: the limit order is Filled, not Cancel
            assert_eq!(
                order.state().reason(),
                TerminationReason::Filled,
                "{:#?}",
                portfolio
            );
            assert_eq!(order.state().leaves(), Quantity::ZERO, "{:#?}", portfolio);
        }
    }

    /// The cancel overtakes the order: the venue refuses it because it doesn't know the order yet.
    ///
    /// Expected: the refused cancel is retried, and the retry cancels the order once it's acked.
    #[test]
    fn cancel_refused_because_the_venue_did_not_have_the_order_yet() {
        let (mut oms, mut portfolio, mut sink) = setup();
        let instrument = spy();
        let rms = NaiveRms;
        let mut desired = HashMap::from_iter([(instrument, Desired::new())]);

        let q = nz_qty("2");
        let lmt = build_lmt(instrument, q, px("101"), Side::Buy);
        let id_lmt = lmt.order_id();
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .set_desired_orders(vec![lmt]);

        // 1. Send
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 1, "{:#?}", sink.sent);
        check_oms_state(&oms, 1, 0, 0);

        // 2. `Strategy` drops the order before the ack
        desired
            .get_mut(&instrument)
            .expect("should have instrument")
            .remove_order(id_lmt);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 2, "{:#?}", sink.sent);
        assert_matches!(sink.sent[1], Request::CancelOrder(instr, id) if instrument == instr && id == id_lmt);
        check_oms_state(&oms, 1, 0, 1);

        // 3. Refused: the venue hasn't seen the order yet. The next reconcile asks again.
        oms.on_exec(&ExecEvent::CancelResponse(id_lmt, false), &mut portfolio);
        check_oms_state(&oms, 1, 0, 0);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 3, "{:#?}", sink.sent);
        assert_matches!(sink.sent[2], Request::CancelOrder(instr, id) if instrument == instr && id == id_lmt);
        check_oms_state(&oms, 1, 0, 1);

        // 4. The order reaches the venue, then the retried cancel does
        oms.on_exec(&ExecEvent::Ack(id_lmt), &mut portfolio);
        check_oms_state(&oms, 0, 1, 1);
        oms.on_exec(&ExecEvent::CancelResponse(id_lmt, true), &mut portfolio);
        oms.reconcile(&desired, &portfolio, &rms, &mut sink);
        assert_eq!(sink.sent.len(), 3, "{:#?}", sink.sent);
        check_oms_state(&oms, 0, 0, 0);

        assert!(portfolio.fills().is_empty(), "{:#?}", portfolio);
        assert_eq!(
            portfolio.position(&instrument),
            Position::Flat,
            "{:#?}",
            portfolio
        );
        let cancelled = &portfolio.orders()[*portfolio
            .orders_idx()
            .get(&id_lmt)
            .expect("cancelled order should be indexed")];
        assert_eq!(
            cancelled.state().reason(),
            TerminationReason::Cancel,
            "{:#?}",
            portfolio
        );
        assert_eq!(cancelled.state().leaves(), q.qty(), "{:#?}", portfolio);
    }
}

/// The wait after a reject: no new order for the instrument until its timer comes due.
mod backoff {
    use foldhash::HashMap;
    use instrid::{
        asset::{Asset, AssetClass},
        instruments::{Instrument, Stock},
        mic::Mic,
    };
    use tradeprim::{Side, currency::Currency, position::Position};

    use super::{Request, TestSink, build_fill, build_lmt, nz_qty, px, setup, spy};
    use crate::{
        desired::Desired,
        manager::Oms,
        order::Order,
        portfolio::Portfolio,
        protocol::{ExecEvent, RejectReason, Timer},
        rms::{HaltedRms, NaiveRms},
    };

    pub(super) fn qqq() -> Instrument {
        Instrument::Stock(Stock::new(
            Asset::new("QQQ", AssetClass::Equity).unwrap(),
            Asset::new("USD", AssetClass::Currency).unwrap(),
            Mic::arcx(),
            Currency::usd().into(),
        ))
    }

    pub(super) fn want(lots: &str) -> Desired {
        let mut desired = Desired::new();
        desired.set_desired_position(Position::Long(nz_qty(lots)));
        desired
    }

    /// What the OMS asked for since the last call, readably.
    pub(super) fn asked(sink: &mut TestSink) -> Vec<String> {
        sink.sent
            .drain(..)
            .map(|request| match request {
                Request::SendOrder(order) => {
                    let who = if order.instrument() == spy() {
                        "SPY"
                    } else {
                        "QQQ"
                    };
                    format!("send {who} {:?} {}", order.side(), order.quantity().qty())
                }
                Request::StartTimer(Timer::Backoff(i), wait) => {
                    let who = if i == spy() { "SPY" } else { "QQQ" };
                    format!("wait {who} {wait:?}")
                }
                other => format!("{other:?}"),
            })
            .collect()
    }

    pub(super) fn reject(
        oms: &mut Oms,
        pf: &mut Portfolio,
        sink: &TestSink,
        i: usize,
    ) -> Order<crate::order::New> {
        let Request::SendOrder(order) = sink.sent[i] else {
            panic!("{:?}", sink.sent[i])
        };
        oms.on_exec(
            &ExecEvent::Reject(order.order_id(), RejectReason::Venue("no".into())),
            pf,
        );
        order
    }

    /// The reject is answered with a wait, not with a new order; the events in between send
    /// nothing; once it's over, the order goes out again.
    #[test]
    fn a_reject_holds_new_orders_until_the_wait_is_over() {
        let (mut oms, mut pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);

        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert!(asked(&mut sink).is_empty());

        oms.on_backoff_over(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);
    }

    #[test]
    fn rejects_in_a_row_double_the_wait_up_to_a_minute() {
        let (mut oms, mut pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);
        let mut waits = Vec::new();
        for _ in 0..8 {
            oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
            reject(&mut oms, &mut pf, &sink, 0);
            sink.sent.clear();
            oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
            waits.extend(asked(&mut sink));
            oms.on_backoff_over(&spy());
        }
        assert_eq!(
            waits,
            [
                "wait SPY 1s",
                "wait SPY 2s",
                "wait SPY 4s",
                "wait SPY 8s",
                "wait SPY 16s",
                "wait SPY 32s",
                "wait SPY 60s",
                "wait SPY 60s"
            ]
        );
    }

    /// Rejected twice (1 s, 2 s), then acked and filled: the next reject waits 1 s again.
    #[test]
    fn an_order_that_goes_through_brings_the_wait_back_to_a_second() {
        let (mut oms, mut pf, mut sink) = setup();
        let mut desired = HashMap::from_iter([(spy(), want("1"))]);
        for _ in 0..2 {
            oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
            reject(&mut oms, &mut pf, &sink, 0);
            sink.sent.clear();
            oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
            sink.sent.clear();
            oms.on_backoff_over(&spy());
        }
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        let Request::SendOrder(order) = sink.sent[0] else {
            panic!("{:?}", sink.sent)
        };
        oms.on_exec(&ExecEvent::Ack(order.order_id()), &mut pf);
        let fill = build_fill(&oms.working()[&order.order_id()], nz_qty("1"), px("100"));
        oms.on_exec(&ExecEvent::Fill(fill), &mut pf);
        sink.sent.clear();

        desired.insert(spy(), want("2"));
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        sink.sent.clear();
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);
    }

    /// Two orders out, both rejected: they were sent before the wait began, so the second
    /// neither starts another wait nor doubles the next one.
    #[test]
    fn a_reject_while_waiting_changes_nothing() {
        let (mut oms, mut pf, mut sink) = setup();
        let mut desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        desired.insert(spy(), want("3"));
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        reject(&mut oms, &mut pf, &sink, 1);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1", "send SPY Buy 2"]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);

        oms.on_backoff_over(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        assert_eq!(asked(&mut sink), ["send SPY Buy 3"]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 2s"]);
    }

    /// The strategy answers a refused limit order with a new one: it waits too.
    #[test]
    fn a_new_limit_order_waits_too() {
        let (mut oms, mut pf, mut sink) = setup();
        let mut desired = HashMap::from_iter([(spy(), Desired::new())]);
        let first = build_lmt(spy(), nz_qty("1"), px("99"), Side::Buy);
        desired
            .get_mut(&spy())
            .unwrap()
            .set_desired_orders(vec![first]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        sink.sent.clear();

        let second = build_lmt(spy(), nz_qty("1"), px("98"), Side::Buy);
        desired
            .get_mut(&spy())
            .unwrap()
            .set_desired_orders(vec![second]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);

        oms.on_backoff_over(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);
    }

    #[test]
    fn other_instruments_go_on() {
        let (mut oms, mut pf, mut sink) = setup();
        let mut desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        sink.sent.clear();

        desired.insert(qqq(), want("1"));
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s", "send QQQ Buy 1"]);
    }

    /// The wait starts even while nothing may be sent: otherwise it would never end.
    #[test]
    fn the_wait_starts_while_trading_is_halted() {
        let (mut oms, mut pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        sink.sent.clear();

        oms.reconcile(&desired, &pf, &HaltedRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);
    }
}

/// A closed market: no new order for the instrument until it opens.
mod closed_market {
    use foldhash::HashMap;
    use tradeprim::Side;

    use super::{
        Request,
        backoff::{asked, qqq, reject, want},
        build_lmt, nz_qty, px, setup, spy,
    };
    use crate::{desired::Desired, protocol::ExecEvent, rms::NaiveRms};

    #[test]
    fn a_market_order_waits_for_the_open() {
        let (mut oms, pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);

        oms.on_market_closed(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert!(asked(&mut sink).is_empty());

        oms.on_market_open(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);
    }

    /// What goes out is what is wanted at the open, not at the close.
    #[test]
    fn the_order_is_made_at_the_open() {
        let (mut oms, pf, mut sink) = setup();
        let mut desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.on_market_closed(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);

        desired.insert(spy(), want("3"));
        oms.on_market_open(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 3"]);
    }

    /// The limit order sent before the close is cancelled in the closed market; the new one
    /// waits.
    #[test]
    fn a_cancel_goes_out_and_a_new_limit_order_waits() {
        let (mut oms, mut pf, mut sink) = setup();
        let first = build_lmt(spy(), nz_qty("1"), px("99"), Side::Buy);
        let second = build_lmt(spy(), nz_qty("2"), px("98"), Side::Buy);
        let mut desired = HashMap::from_iter([(spy(), Desired::new())]);
        desired
            .get_mut(&spy())
            .unwrap()
            .set_desired_orders(vec![first]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        oms.on_exec(&ExecEvent::Ack(first.order_id()), &mut pf);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);

        oms.on_market_closed(&spy());
        desired
            .get_mut(&spy())
            .unwrap()
            .set_desired_orders(vec![second]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        let [Request::CancelOrder(_, cancelled)] = sink.sent[..] else {
            panic!("{:?}", sink.sent)
        };
        assert_eq!(cancelled, first.order_id());
        sink.sent.clear();

        oms.on_exec(&ExecEvent::CancelResponse(first.order_id(), true), &mut pf);
        oms.on_market_open(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 2"]);
    }

    #[test]
    fn other_instruments_go_on() {
        let (mut oms, pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1")), (qqq(), want("1"))]);
        oms.on_market_closed(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send QQQ Buy 1"]);
    }

    /// The end of the wait after a reject doesn't open the market.
    #[test]
    fn the_wait_after_a_reject_ends_and_the_order_still_waits() {
        let (mut oms, mut pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        sink.sent.clear();
        oms.on_market_closed(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);

        oms.on_backoff_over(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert!(asked(&mut sink).is_empty());

        oms.on_market_open(&spy());
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["send SPY Buy 1"]);
    }

    /// Nor does the open end the wait after a reject.
    #[test]
    fn a_market_that_opens_during_the_wait_after_a_reject_leaves_it() {
        let (mut oms, mut pf, mut sink) = setup();
        let desired = HashMap::from_iter([(spy(), want("1"))]);
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        reject(&mut oms, &mut pf, &sink, 0);
        oms.on_market_closed(&spy());
        oms.on_market_open(&spy());
        sink.sent.clear();
        oms.reconcile(&desired, &pf, &NaiveRms, &mut sink);
        assert_eq!(asked(&mut sink), ["wait SPY 1s"]);
    }
}
