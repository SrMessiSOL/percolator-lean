"""Signed proposal, Incentives scheduling, conditional veto and release traces."""
from struct import pack, unpack_from
import unittest

from test_svm import Market, PASS, FAIL, VOID, SYSTEM, address, meta, replace
from bank import TOKEN, ADD_TARGET, SET_WEIGHT, SET_RATE, CORE
from solders.instruction import Instruction


class WindDown(Market):
    def test_core_resolution_keeps_both_conditional_holds(self):
        # Accrue a second set of fees, then leave both books empty
        # while the original and veto budgets are still reserved.
        self.accrue()
        proposal = self.propose()
        decision = self.open_decision(proposal)
        self.assertEqual(len(self.data(self.market)), 472)
        self.assertEqual(self.word(self.market, 464), 0)
        self.assertEqual(self.word(self.market, 456), 0)
        self.assertEqual(self.word(self.market, 400), 10_000)
        self.assertEqual(self.word(self.cfg, 304), 9_800)
        last, age = self.word(self.market, 288), self.word(self.market, 264)
        wind_down = Instruction(CORE, bytes([14]), [meta(self.market, "w")])
        resolve = Instruction(CORE, bytes([16]), [meta(self.market, "w")])
        self.vm.warp_to_slot(last + age)
        self.send(wind_down, reject=True)
        self.vm.warp_to_slot(last + age + 1)
        self.send(wind_down)
        self.assertEqual(self.word(self.market, 456), last + age + 1)
        self.send(resolve, reject=True)
        self.vm.warp_to_slot(last + age + 2)
        self.send(resolve)
        self.assertEqual(self.data(self.market)[4], 2)
        self.assertEqual(self.collect(), 10_000)
        self.assertEqual(unpack_from("<2Q", self.data(decision), 168), (100, 100))
        self.assertEqual(self.word(self.cfg, 304), 19_800)
        self.assertEqual(self.balance(self.cash), 20_000)
        self.vm.warp_to_slot(self.word(decision, 160))
        self.send(self.finalize_ix(decision, proposal))
        self.assertEqual((self.word(decision, 200), self.word(decision, 176)), (VOID, 0))
        self.assertEqual(self.word(self.cfg, 304), 20_000)
        self.assertEqual(self.supply(), 10_000)
        self.start(20_000)
        # Redeem every user share. The initial, unowned shares are still
        # backed by the cross-margin buffer. Neither Reward nor B can take it.
        out = self.wallet(self.quote, self.alice)
        self.send(Instruction(self.buffer_pools, pack("<B2Q", 2, 99_000, 99_000), [
            meta(self.cross_margin, "w"), meta(self.cross_margin_receipt, "w"), meta(self.alice, "s"),
            meta(self.dex), meta(self.market, "w"), meta(out, "w"), meta(self.quote),
            meta(self.vault, "w"), meta(TOKEN), meta(CORE)]))
        self.assertEqual(self.balance(out), 99_000)
        self.assertEqual(self.word(self.cross_margin_receipt, 8), 0)
        self.assertEqual(self.word(self.cross_margin, 16), 1_000)
        self.send(Instruction(CORE, bytes([26]), [meta(self.market, "w"), meta(self.payer, "w")]),
                  reject=True)
        self.assertEqual(self.word(self.market, 368), 1_000)
        self.assertEqual(self.balance(self.cash), 20_000)


class EmptyReserves(Market):
    """Use another cross-margin buffer target to earn COIN. The fee market has no deposits."""

    def _cross_margin_receipt(self):
        self.fee_market = self.dex, self.market, self.vault, self.cross_margin, self.bankruptcy_buffer, self.reward
        self.reward = self.key()
        self._market()
        return super()._cross_margin_receipt()

    def _first_claim(self, receipt):
        distributor = super()._first_claim(receipt)
        self.dex, self.market, self.vault, self.cross_margin, self.bankruptcy_buffer, self.reward = self.fee_market
        return distributor

    def test_closed_market_returns_the_budget_to_an_ordinary_epoch(self):
        self.accrue()
        p = self.propose()
        d = self.open_decision(p)
        last, age = self.word(self.market, 288), self.word(self.market, 264)
        self.vm.warp_to_slot(last + age + 1)
        self.send(Instruction(CORE, bytes([14]), [meta(self.market, "w")]))
        self.vm.warp_to_slot(last + age + 2)
        self.send(Instruction(CORE, bytes([16]), [meta(self.market, "w")]))
        close = Instruction(CORE, bytes([26]), [meta(self.market, "w"), meta(self.payer, "w")])
        self.send(close, reject=True)
        self.assertEqual(self.collect(), 10_000)
        self.assertEqual(self.data(self.market)[352:408], bytes(56))
        self.send(close)
        self.assertFalse(self.vm.get_balance(self.market))
        self.assertEqual(unpack_from("<2Q", self.data(d), 168), (100, 100))
        self.vm.warp_to_slot(max(self.word(d, 160), self.vm.get_clock().slot))
        self.send(self.finalize_ix(d, p))
        self.assertEqual(self.word(d, 200), VOID)
        self.assertEqual(self.word(self.cfg, 304), 20_000)
        ix = self._funding_ix(1)
        self.send(ix)
        self.assertEqual(self.word(ix.accounts[1].pubkey, 48), 20_000)
        self.assertEqual(self.word(self.cfg, 304), 0)
        self.assertEqual(self.balance(self.cash), 20_000)
        self.assertFalse(self.vm.get_balance(self.market))


class Delivery(Market):
    """Each trace starts with a real approval and two independently reserved caps."""

    def approve(self, kind=SET_RATE, prices=(6, 5), *, value=None):
        self.kind = kind
        self.watch = self.target
        if value is None:
            value = {SET_RATE: 7_500, SET_WEIGHT: 9_000, ADD_TARGET: 2_000}[kind]
        if kind == ADD_TARGET:
            # A veto closes only the Incentives record. A fresh proposal can
            # add the very same BufferPools target again.
            if not self.vm.get_balance(self.bankruptcy_buffer):
                self.send(Instruction(self.buffer_pools, pack("<B2Q", 7, 0, 0), [
                    meta(self.bankruptcy_buffer, "w"), meta(self.payer, "sw"), meta(self.market), meta(self.dex),
                    meta(self.quote), meta(CORE), meta(SYSTEM)]))
            self.added = self.watch = address(self.inc, b"inct", self.distributor, self.bankruptcy_buffer)
            self.proposal = self.propose(kind, value, self.bankruptcy_buffer)
            base = self.open_decision_ix(self.proposal)
            self.send(base, reject=True)
            opening = self.ix(24, [*base.accounts[:4], meta(self.distributor), meta(self.bankruptcy_buffer),
                                   meta(self.added), meta(self.inc)])
            self.send(replace(opening, 6, meta(self.target)), reject=True)
            self.send(opening)
            self.original = opening.accounts[0].pubkey
            self.assertEqual(self.data(self.original)[104:136], bytes(self.added))
        else:
            self.proposal = self.propose(kind, value)
            self.original = self.open_decision(self.proposal)
        self.mark = address(self.inc, b"inca", self.distributor, self.proposal)
        self.apply_ix = self.change(self.proposal).apply_instruction(self.alice)
        self.paired(self.original, *prices)
        self.send(self.apply_ix, reject=True)
        self.send(self.finalize_ix(self.original, self.proposal))
        self.assertEqual((self.word(self.original, 200), self.data(self.proposal)[4]), (PASS, 1))
        self.assertEqual(self.word(self.proposal, 112), value)
        self.assertEqual((self.word(self.original, 176), self.word(self.cfg, 304)), (100, 9_900))
        self.deadline = self.word(self.original, 160)
        self.before = self.data(self.distributor), self.data(self.target)

    def activation_epoch(self, slot):
        # Incentives #458 leaves the configured number of whole epochs
        # between the epoch of application and the start of activation.
        return (slot - self.origin) // self.length + self.delay + 1

    def schedule(self):
        epoch = self.activation_epoch(self.vm.get_clock().slot)
        self.send(self.apply_ix)
        self.send(self.apply_ix, reject=True)
        number = self.word(self.proposal, 40)
        value = self.word(self.proposal, 112)
        if self.kind == SET_RATE:
            self.assertEqual(unpack_from("<5Q", self.data(self.distributor), 160),
                             (10_000, value, epoch, 1, number))
        else:
            active = 0 if self.kind == ADD_TARGET else 8_000
            self.assertEqual(unpack_from("<4Q", self.data(self.watch), 104),
                             (active, value, epoch, number))
        self.deadline = self.origin + epoch * self.length
        self.scheduled = self.data(self.distributor), self.data(self.watch)
        self.send(self.revoke_ix(self.proposal), reject=True)

    def open_veto_ix(self, veto):
        return self.ix(21, [
            meta(self.create(304), "sw"), meta(self.terms), meta(self.original, "w"),
            meta(self.proposal), meta(veto, "w"), meta(self.distributor), meta(self.watch), meta(self.mark)])

    def challenge(self):
        self.counter = self.veto(self.proposal)
        opening = self.open_veto_ix(self.counter)
        self.session = opening.accounts[0].pubkey
        self.send(opening)
        self.assertEqual(self.data(self.session)[72:136], bytes(self.counter) + bytes(self.original))
        self.assertEqual(self.word(self.session, 168), 100)
        self.assertEqual((self.word(self.original, 176), self.word(self.cfg, 304)), (0, 9_900))
        self.send(self.open_veto_ix(self.veto(self.proposal)), reject=True)
        self.send(self.release_ix(self.original), reject=True)
        prefix = self.finalize_ix(self.session, self.counter)
        self.deliver = self.ix(22, [
            *prefix.accounts, meta(self.original), meta(self.proposal, "w"),
            meta(self.distributor, "w"), meta(self.watch, "w"), meta(self.inc), meta(self.alice, "w"),
            meta(self.mark)])
        self.send(self.deliver, reject=True)

    def release_ix(self, decision):
        accounts = [meta(decision, "w"), meta(self.terms), meta(self.cfg, "w")]
        veto = decision != self.original
        if veto:
            accounts.append(meta(self.original))
        return self.ix(25 if veto else 23, [
            *accounts, meta(self.proposal), meta(self.distributor), meta(self.watch), meta(self.mark)])

    def release(self, decision, held=100):
        release = self.release_ix(decision)
        self.assertEqual((self.word(decision, 176), self.word(self.cfg, 304)), (held, 9_900))
        self.vm.warp_to_slot(self.deadline - 1)
        self.send(release, reject=True)
        self.vm.warp_to_slot(self.deadline)
        self.send(release)
        self.assertEqual((self.word(decision, 176), self.word(self.cfg, 304)), (0, 9_900 + held))
        self.send(release, reject=True)

    def resolve(self, outcome):
        self.send(self.finalize_ix(self.session, self.counter), reject=True)
        self.send(self.deliver)
        self.assertEqual(self.word(self.session, 200), outcome)
        self.assertEqual(self.data(self.counter)[4], int(outcome == PASS))
        self.assertEqual(self.data(self.proposal)[4], 2 if outcome == PASS else 1)
        self.send(self.deliver, reject=True)
        if outcome == PASS:
            self.assertEqual((self.data(self.distributor), self.data(self.target)), self.before)
            self.send(self.apply_ix, reject=True)
        else:
            self.assertEqual((self.data(self.distributor), self.data(self.watch)), self.scheduled)

    def matched_veto(self, prices):
        """Revoke has two unmatched lots and keep has one, making the settlement leg visible."""
        yes, no = self.open_books(self.session)
        buyer, seller = self.user(0, 10), self.user(3, 2)
        self.deposit(self.session, buyer, quote=10)
        self.deposit(self.session, seller, coin=3, quote=2)
        for book, price, lots in ((yes, prices[0], 3), (no, prices[1], 2)):
            self.order(self.session, book, buyer, True, price, 1)
            self.order(self.session, book, seller, False, price, lots)
        self.seal(self.session, yes, no)
        return buyer, seller

    def ceiling(self, outcome):
        self.approve(prices=(8, 1))
        self.schedule()
        self.challenge()
        self.paired(self.session, 8, 1)
        self.resolve(outcome)
        self.release(self.session)

    def pool_ix(self, target, epoch):
        pool = address(self.inc, b"incp", target, pack("<Q", epoch))
        return Instruction(self.inc, pack("<BQ", 1, epoch), [
            meta(self.distributor, "w"), meta(target, "w"), meta(pool, "w"),
            meta(self.payer, "sw"), meta(SYSTEM)])


class SignedDelivery(Delivery):
    def test_rate_stronger_veto_burns_revoke_residual(self):
        self.approve()
        self.schedule()
        self.challenge()
        self.matched_veto((7, 5))
        self.resolve(PASS)
        self.assertEqual(self.supply(), 9_998)
        self.release(self.session, held=86)

    def test_equal_advantage_keeps_rate_and_burns_keep_residual(self):
        self.approve()
        self.schedule()
        self.challenge()
        self.matched_veto((6, 5))
        self.resolve(FAIL)
        self.assertEqual(self.supply(), 9_999)
        self.release(self.session, held=95)

    def pool_at_activation(self, kind, expected_cap):
        self.approve(kind)
        self.schedule()
        target = self.watch if kind == ADD_TARGET else self.target
        epoch = (self.deadline - self.origin) // self.length
        opening = self.pool_ix(target, epoch)
        pool = opening.accounts[2].pubkey
        self.vm.warp_to_slot(self.deadline - 1)
        self.send(opening, reject=True)
        self.vm.warp_to_slot(self.deadline)
        self.send(opening)
        self.assertEqual(self.data(pool)[:4], b"INCP")
        self.assertEqual((self.word(pool, 40), self.word(pool, 48)), (epoch, expected_cap))
        self.assertEqual(self.data(pool)[72:104], bytes(target))
        self.send(opening, reject=True)
        self.send(self.apply_ix, reject=True)
        self.send(self.release_ix(self.original))
        self.assertEqual((self.word(self.original, 176), self.word(self.cfg, 304)), (0, 10_000))
        self.send(self.release_ix(self.original), reject=True)

    def test_rate_governs_real_epoch_pool(self):
        self.pool_at_activation(SET_RATE, 12_500 * 7_500 // 10_000 * 8_000 // 10_000)

    def test_proposed_target_earns_its_first_real_cap(self):
        self.pool_at_activation(ADD_TARGET, 12_500 * 2_000 // 10_000)
        self.assertEqual(unpack_from("<3Q", self.data(self.added), 104), (2_000, 0, 0))

    def test_first_weight_consumed_by_open_pool_cannot_be_vetoed(self):
        self.approve(SET_WEIGHT)
        self.assertEqual(self.word(self.proposal, 40), 0)
        application_deadline = self.deadline
        self.challenge()
        self.schedule()
        buyer, seller = self.matched_veto((7, 5))
        self.assertLess(self.deadline, application_deadline)
        self.vm.warp_to_slot(self.deadline)
        epoch = (self.deadline - self.origin) // self.length
        self.send(self.pool_ix(self.target, epoch))
        self.assertEqual(unpack_from("<4Q", self.data(self.target), 104), (9_000, 0, 0, 0))
        self.scheduled = self.data(self.distributor), self.data(self.target)
        self.send(replace(self.deliver, 14, meta(self.key())), reject=True)
        self.resolve(VOID)
        self.withdraw(self.session, buyer, coin=0, quote=10)
        self.withdraw(self.session, seller, coin=3, quote=2)
        self.assertEqual((self.supply(), self.word(self.cfg, 304)), (10_000, 10_000))

    def test_weight_revoke_at_last_slot(self):
        self.approve(SET_WEIGHT)
        now = self.vm.get_clock().slot
        last = now + self.length - 1 - (now - self.origin) % self.length
        self.vm.warp_to_slot(last)
        self.schedule()
        self.assertEqual(self.deadline - (last + 1), self.delay * self.length)
        self.challenge()
        self.paired(self.session, 7, 5)
        self.vm.warp_to_slot(self.deadline - 1)
        self.resolve(PASS)
        self.release(self.session)

    def test_added_target_revoke_refunds_only_recorded_rent_payer(self):
        self.approve(ADD_TARGET)
        self.schedule()
        self.challenge()
        self.paired(self.session, 7, 5)
        refund = self.vm.get_balance(self.alice) + self.vm.get_balance(self.added)
        self.send(replace(self.deliver, 13, meta(self.bob, "w")), reject=True)
        self.resolve(PASS)
        self.assertEqual(self.vm.get_balance(self.added) or 0, 0)
        self.assertEqual(self.vm.get_balance(self.alice), refund)
        self.release(self.session)

    def test_veto_before_scheduling_prevents_application(self):
        self.approve()
        self.challenge()
        self.paired(self.session, 7, 5)
        self.resolve(PASS)
        self.release(self.session)

    def test_no_veto_no_schedule_releases_once_at_apply_deadline(self):
        self.approve()
        self.release(self.original)
        self.send(self.apply_ix, reject=True)
        self.send(self.open_veto_ix(self.veto(self.proposal)), reject=True)

    def test_late_schedule_extends_hold_beyond_original_deadline(self):
        self.approve(SET_WEIGHT)
        original_limit = self.deadline
        self.vm.warp_to_slot(original_limit - 1)
        self.schedule()
        self.assertGreater(self.deadline, original_limit)
        self.vm.warp_to_slot(original_limit)
        self.send(self.release_ix(self.original), reject=True)
        self.release(self.original)

    def test_missing_veto_books_leave_schedule_intact(self):
        self.approve()
        self.schedule()
        self.challenge()
        self.vm.warp_to_slot(self.word(self.session, 152))
        self.resolve(VOID)
        self.release(self.session)

    def test_expired_delivery_refunds_orders_and_releases_once(self):
        self.approve()
        self.schedule()
        self.challenge()
        buyer, seller = self.matched_veto((7, 5))
        self.vm.warp_to_slot(self.deadline)
        self.resolve(VOID)
        self.assertEqual((self.word(self.session, 176), self.word(self.cfg, 304)), (0, 10_000))
        self.send(self.release_ix(self.session), reject=True)
        self.withdraw(self.session, buyer, coin=0, quote=10)
        self.withdraw(self.session, seller, coin=3, quote=2)
        self.assertEqual(self.supply(), 10_000)

    def test_ceiling_strict(self):
        self.ceiling(FAIL)


class FrozenRate(Delivery):
    veto_pot = 600

    def test_ordinary_reward_repricing_cannot_reprice_the_veto(self):
        self.watch = self.target
        self.proposal = self.propose()
        self.original = self.open_decision(self.proposal)
        self.mark = address(self.inc, b"inca", self.distributor, self.proposal)
        self.assertEqual(self.word(self.original, 192), 1)
        self.start(9_300)
        receipt = self.create(120)
        self.send(self.ix(2, [meta(self.cfg), meta(self.epoch, "w"), meta(receipt, "sw"),
                               meta(self.alice, "s"), meta(self.source, "w"), meta(self.escrow, "w"),
                               meta(TOKEN)], pack("<Q", 20)))
        self.paired(self.original, 6, 5)
        self.send(self.ix(3, [meta(self.cfg, "w"), meta(self.epoch, "w"), meta(self.reward),
                               meta(self.escrow, "w"), meta(self.coin, "w"), meta(TOKEN)]))
        self.assertEqual((self.word(self.cfg, 280), self.supply()), (2_000, 9_980))
        self.send(self.finalize_ix(self.original, self.proposal))
        self.counter = self.veto(self.proposal)
        ix = self.open_veto_ix(self.counter)
        self.send(ix)
        d = ix.accounts[0].pubkey
        # Recomputing from 2,000 instead of the original 1,000 would reserve two.
        self.assertEqual((self.word(d, 168), self.word(d, 184)), (600, 1))
        yes, no = self.open_books(d)
        buyer, seller = self.user(0, 10), self.user(90, 10)
        self.deposit(d, buyer, quote=10)
        self.deposit(d, seller, coin=90, quote=10)
        for book, price, lots in ((yes, 7, 90), (no, 5, 1)):
            self.order(d, book, buyer, True, price, 1)
            self.order(d, book, seller, False, price, lots)
        self.seal(d, yes, no)
        self.assertEqual((self.word(yes, 120), self.word(yes, 128)), (84, 588))


class ExactCeiling(Delivery):
    interval = 40
    pot = veto_pot = 50
    exception = 1

    def test_display_rounding_does_not_grant_the_exception(self):
        self.kind, self.watch = SET_RATE, self.target
        self.proposal = self.propose()
        self.original = self.open_decision(self.proposal)
        self.mark = address(self.inc, b"inca", self.distributor, self.proposal)
        self.apply_ix = self.change(self.proposal).apply_instruction(self.alice)
        for _ in range(2):
            self.paired(self.original, 8, 1)
        self.send(self.finalize_ix(self.original, self.proposal))
        self.schedule()
        self.challenge()
        self.paired(self.session, 8, 1)
        self.paired(self.session, 8, 2)
        # Truncating the KEEP average of 1.5 would admit a false 8/1 match.
        self.assertEqual(unpack_from("<4Q", self.data(self.session), 232), (640, 0, 120, 0))
        self.resolve(FAIL)
        self.release(self.session)


class SignedCeilingException(Delivery):
    exception = 1

    def test_ceiling_match_only_in_exception_experiment(self):
        self.ceiling(PASS)


if __name__ == "__main__":
    unittest.main()
