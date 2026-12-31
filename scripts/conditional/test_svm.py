"""Signed LiteSVM coverage of the conditional Reward handlers.

CI checks for the ELF before running this suite. Discovery of the arithmetic
tests without an ELF works without solders. All sizes and amounts are fixtures.
"""
from pathlib import Path
from struct import pack, unpack_from
import unittest

if not (Path(__file__).resolve().parents[2] / "build" / "conditional.so").is_file():
    raise unittest.SkipTest("build/conditional.so is required for signed auctions")

from bank import SET_WEIGHT, ConditionalBank, Error, Instruction, PROGRAM, SYSTEM, TOKEN, PERIOD, address, meta, replace


PASS, FAIL, VOID = 1, 2, 3


class Terms(ConditionalBank):
    """Configure a realm with the actual Incentives clock."""

    interval = PERIOD
    exception = 0
    lot = 1
    pot = veto_pot = 100

    def setUp(self):
        super().setUp()
        self.terms = address(PROGRAM, b"BTRM", self.realm)

    def configure_ix(self):
        return self.ix(8, [
            meta(self.terms, "w"), meta(self.payer, "sw"), meta(self.realm, "s"),
            meta(self.cfg, "s"), meta(self.distributor), meta(self.inc), meta(SYSTEM)],
            pack("<9Q", self.interval, 1, 1, self.lot, 1, 10_000,
                 self.pot, self.veto_pot, self.exception))

    def configure(self):
        self.send(self.configure_ix())
        self.assertGreaterEqual(self.delay * self.length, self.period + self.length)
        terms = self.data(self.terms)
        self.assertEqual(terms[:4], b"BTRM")
        self.assertEqual(terms[8:136], b"".join(map(bytes, (
            self.realm, self.cfg, self.distributor, self.inc))))
        self.assertEqual(unpack_from("<13Q", terms, 136),
                         (self.period, self.interval, self.period // self.interval, 1, 1, self.lot, 1,
                          10_000, self.pot, self.veto_pot, self.exception, self.length, self.delay))


class SignedDistributorDelay(Terms):
    def initialize_incentives(self, cfg, auth):
        # Use the same live realm for both calls. Only the delay changes.
        bad = self.init_incentives_ix(cfg, auth, 4)
        failed = self.send(bad, reject=True)
        self.assertEqual(failed.err().err, Error.InvalidArgument)
        super().initialize_incentives(cfg, auth)

    def test_two_votes_need_five_epochs(self):
        self.assertEqual((self.period, self.length, self.delay), (80, 32, 5))
        self.assertEqual(2 * self.period, self.delay * self.length)
        self.configure()


class SignedFullDelay(Terms):
    activation_delay = 2
    period = interval = 16

    def test_both_complete_epochs_count_after_458(self):
        self.assertLess((self.delay - 1) * self.length, self.period + self.length)
        self.configure()


class SignedExactDelay(Terms):
    activation_delay = 2
    period = interval = 32

    def test_vote_and_epoch_fit_exactly(self):
        self.assertEqual(self.delay * self.length, self.period + self.length)
        self.configure()


class SignedShortDelay(Terms):
    activation_delay = 1
    period = interval = 16

    def test_two_short_votes_fit_but_a_vote_plus_an_epoch_exceeds_the_delay(self):
        self.assertEqual(self.delay * self.length, 2 * self.period)
        self.assertLess(self.delay * self.length, self.period + self.length)
        result = self.send(self.configure_ix(), reject=True)
        self.assertEqual(result.err().err, Error.InvalidArgument)
        self.assertIsNone(self.vm.get_account(self.terms))


class Market(Terms):
    """Clients for B. Prices 1..8 map to instruction ticks 0..7."""

    def setUp(self):
        super().setUp()
        self.configure()
        self.nonce, self.sponsor = 0, self.key()
        self.vm.airdrop(self.sponsor, 500_000_000)

    def open_decision_ix(self, proposal):
        watch = self.target if self.data(proposal)[5] == SET_WEIGHT else self.distributor
        mark = address(self.inc, b"inca", self.distributor, proposal)
        return self.ix(9, [meta(self.create(304), "sw"), meta(self.terms),
                           meta(self.cfg, "w"), meta(proposal, "w"), meta(watch), meta(mark),
                           meta(self.cash), meta(TOKEN)])

    def open_decision(self, proposal):
        ix = self.open_decision_ix(proposal)
        decision = ix.accounts[0].pubkey
        available = self.free_quote()
        start = self.vm.get_clock().slot
        self.send(ix)
        data = self.data(decision)
        self.assertEqual(data[:4], b"BSES")
        self.assertEqual(data[8:104], bytes(self.terms) + bytes(self.cfg) + bytes(proposal))
        self.assertEqual(unpack_from("<3Q", data, 136),
                         (self.word(proposal, 40), start, start + self.period))
        reserve = (self.pot + self.veto_pot) * (self.period // self.interval)
        self.assertEqual(self.free_quote(), available - reserve)
        return decision

    def prepare(self, op, operator, payer=None):
        payer = payer or self.sponsor
        self.nonce += 1
        seq = pack("<Q", self.nonce)
        tag, size = {26: (b"BPRB", 296), 27: (b"BPRT", 144)}[op]
        account = address(PROGRAM, tag, payer, seq)
        self.send(self.ix(op, [meta(account, "w"), meta(payer, "sw"), meta(SYSTEM)],
                          seq + bytes(operator)))
        raw = self.data(account)
        self.assertEqual((len(raw), raw[:4], raw[8:72]),
                         (size, b"BPRE", bytes(payer) + bytes(operator)))
        return account

    def books_ix(self, decision, yes, no, operator):
        return self.ix(15, [meta(decision, "w"), meta(self.terms), meta(yes, "w"),
                            meta(no, "w"), meta(operator, "s")])

    def open_books(self, decision):
        yes, no = self.prepare(26, self.dao), self.prepare(26, self.dao)
        self.send(self.books_ix(decision, yes, no, self.dao))
        batch = self.word(decision, 208)
        first = self.word(decision, 144) + (batch - 1) * self.interval
        for side, book in enumerate((yes, no)):
            data = self.data(book)
            self.assertEqual(data[:4], b"BBOK")
            self.assertEqual(data[264:], bytes(self.sponsor))
            self.assertEqual(data[8:40], bytes(decision))
            self.assertEqual(unpack_from("<4Q", data, 40), (batch, side, first, first + self.interval))
        return yes, no

    def position(self, decision, trader):
        return address(PROGRAM, b"BPOS", decision, trader[0])

    def position_ix(self, decision, trader):
        return self.ix(10, [meta(self.position(decision, trader), "w"), meta(self.payer, "sw"),
                            meta(decision), meta(trader[0], "s"), meta(SYSTEM)])

    def move_ix(self, op, decision, trader, amount=None):
        owner, coin, quote = trader
        wallet, vault, mint = ((coin, self.escrow, self.coin) if op in (12, 14)
                               else (quote, self.cash, self.quote))
        return self.ix(op, [
            meta(self.position(decision, trader), "w"), meta(decision), meta(self.cfg, "w"),
            meta(owner, "s"), meta(wallet, "w"), meta(vault, "w"), meta(mint),
            meta(self.reward), meta(TOKEN)], b"" if amount is None else pack("<Q", amount))

    def deposit(self, decision, trader, coin=0, quote=0):
        position = self.position(decision, trader)
        if self.vm.get_account(position) is None:
            self.send(self.position_ix(decision, trader))
        raw = self.data(position)
        self.assertEqual(raw[:4], b"BPOS")
        self.assertEqual(raw[8:72], bytes(decision) + bytes(trader[0]))
        before, pending = self.free_quote(), self.word(self.cfg, 312)
        for op, amount, offset in ((11, quote, 72), (12, coin, 80)):
            if amount:
                old = self.word(position, offset)
                self.send(self.move_ix(op, decision, trader, amount))
                self.assertEqual(self.word(position, offset), old + amount)
        self.assertEqual(self.free_quote(), before)
        self.assertEqual(self.word(self.cfg, 312), pending + quote)
        return position

    def withdraw(self, decision, trader, coin, quote):
        """Withdraw the whole balance of each asset and check single use."""
        position = self.position(decision, trader)
        self.assertEqual(unpack_from("<2Q", self.data(position), 72), (quote, coin))
        free, pending = self.free_quote(), self.word(self.cfg, 312)
        for op, wallet, amount in ((13, trader[2], quote), (14, trader[1], coin)):
            before = self.balance(wallet)
            ix = self.move_ix(op, decision, trader)
            if amount:
                self.send(ix)
            self.send(ix, reject=True)
            self.assertEqual(self.balance(wallet), before + amount)
        self.assertEqual(unpack_from("<2Q", self.data(position), 72), (0, 0))
        self.assertEqual(self.free_quote(), free)
        self.assertEqual(self.word(self.cfg, 312), pending - quote)

    def order_ix(self, decision, book, trader, buy, price, lots):
        return self.ix(16, [
            meta(book, "w"), meta(self.position(decision, trader), "w"), meta(self.prepare(27, trader[0]), "w"),
            meta(decision), meta(self.terms), meta(trader[0], "s")], pack("<3Q", buy, price - 1, lots))

    def order(self, decision, book, trader, buy, price, lots):
        ix = self.order_ix(decision, book, trader, buy, price, lots)
        ticket = ix.accounts[2].pubkey
        prior = self.word(book, (136 if buy else 200) + 8 * (price - 1))
        self.send(ix)
        raw = self.data(ticket)
        self.assertEqual(raw[:4], b"BTKT")
        self.assertEqual(raw[112:], bytes(self.sponsor))
        self.assertEqual(raw[8:72], bytes(book) + bytes(self.position(decision, trader)))
        self.assertEqual(unpack_from("<5Q", raw, 72), (buy, price - 1, lots, prior, 0))
        return ticket

    def seal_ix(self, decision, book):
        return self.ix(17, [meta(book, "w"), meta(decision), meta(self.terms)])

    def combine_ix(self, decision, yes, no):
        return self.ix(18, [meta(decision, "w"), meta(self.terms), meta(yes), meta(no)])

    def seal(self, decision, yes, no):
        self.vm.warp_to_slot(self.word(yes, 64))
        for book in (yes, no):
            self.send(self.seal_ix(decision, book))
            self.assertEqual(self.word(book, 88), 1)
        self.send(self.combine_ix(decision, yes, no))
        self.assertEqual(self.word(decision, 216), self.word(yes, 40))

    def paired(self, decision, yes_price, no_price):
        """One balanced batch. Return the books at their exact end slot."""
        yes, no = self.open_books(decision)
        buyer, seller = self.user(0, 10), self.user(self.lot, 2)
        self.deposit(decision, buyer, quote=10)
        self.deposit(decision, seller, coin=self.lot, quote=2)
        for book, price in ((yes, yes_price), (no, no_price)):
            self.order(decision, book, buyer, True, price, 1)
            self.order(decision, book, seller, False, price, 1)
        self.seal(decision, yes, no)
        return yes, no

    def finalize_ix(self, decision, proposal):
        return self.ix(19, [meta(decision, "w"), meta(self.terms), meta(self.cfg, "w"),
                            meta(proposal, "w"), meta(self.escrow, "w"), meta(self.coin, "w"),
                            meta(self.reward), meta(TOKEN)])

    def post_ix(self, decision, book, trader, ticket):
        return self.ix(20, [
            meta(book), meta(self.position(decision, trader), "w"), meta(ticket, "w"),
            meta(decision), meta(self.terms), meta(self.cfg, "w")])


class RentRefund(Market):
    """The transaction fee payer, rent funder and order signer are distinct."""

    def refund(self, ix, cell, payer):
        before = self.vm.get_balance(payer)
        rent = self.vm.get_balance(cell)
        self.assertGreater(rent, 0)
        self.send(ix)
        self.assertEqual(self.vm.get_balance(payer), before + rent)
        self.assertFalse(self.vm.get_balance(cell))
        self.send(ix, reject=True)

    def ticket_close(self, decision, book, ticket):
        return self.ix(29, [meta(ticket, "w"), meta(book, "w"), meta(decision), meta(self.sponsor, "w")])

    def book_close(self, decision, book, payer):
        return self.ix(30, [meta(book, "w"), meta(decision), meta(payer, "w")])

    def test_cancel_only_before_activation(self):
        for op in (26, 27):
            cell = self.prepare(op, self.dao)
            cancel = self.ix(28, [meta(cell, "w"), meta(self.sponsor, "sw")])
            self.send(replace(cancel, 1, meta(self.alice, "sw")), reject=True)
            self.send(replace(cancel, 1, meta(self.sponsor, "w")), reject=True)
            self.refund(cancel, cell, self.sponsor)

    def test_void_without_posts_two_different_payers(self):
        p = self.propose()
        d = self.open_decision(p)
        other = self.key()
        self.vm.airdrop(other, 10_000_000)
        a, b = self.prepare(26, self.dao), self.prepare(26, self.dao, other)
        self.send(self.books_ix(d, a, b, self.alice), reject=True)
        self.send(self.books_ix(d, a, b, self.dao))
        self.assertEqual(self.data(b)[264:], bytes(other))
        self.send(self.ix(28, [meta(a, "w"), meta(self.sponsor, "sw")]), reject=True)
        trader = self.user(0, 10)
        self.deposit(d, trader, quote=10)
        ix = self.order_ix(d, a, trader, True, 2, 1)
        self.send(replace(ix, 2, meta(self.prepare(27, self.bob), "w")), reject=True)
        self.send(ix)
        ticket = ix.accounts[2].pubkey
        cleanup = self.ticket_close(d, a, ticket)
        self.send(cleanup, reject=True)
        self.send(self.book_close(d, b, other), reject=True)
        self.seal(d, a, b)
        self.send(self.finalize_ix(d, p))
        self.assertEqual(self.word(d, 200), VOID)
        self.send(self.book_close(d, a, self.sponsor), reject=True)
        self.send(self.book_close(d, b, self.sponsor), reject=True)
        self.send(replace(cleanup, 1, meta(b, "w")), reject=True)
        self.send(replace(cleanup, 3, meta(other, "w")), reject=True)
        self.refund(cleanup, ticket, self.sponsor)
        self.refund(self.book_close(d, a, self.sponsor), a, self.sponsor)
        self.refund(self.book_close(d, b, other), b, other)
        self.withdraw(d, trader, 0, 10)

    def test_interleave_ticket_close_and_fills(self):
        p = self.propose()
        d = self.open_decision(p)
        yes, no = self.open_books(d)
        buyer, seller = self.user(0, 10), self.user(1, 2)
        self.deposit(d, buyer, quote=10)
        self.deposit(d, seller, coin=1, quote=2)
        tickets = [(book, trader, self.order(d, book, trader, buy, price, 1))
                   for book, price in ((yes, 6), (no, 5))
                   for trader, buy in ((buyer, True), (seller, False))]
        self.seal(d, yes, no)
        self.send(self.finalize_ix(d, p))
        self.assertEqual(self.word(d, 200), PASS)
        for book, trader, ticket in tickets:
            close = self.ticket_close(d, book, ticket)
            self.send(close, reject=True)
            self.send(self.book_close(d, book, self.sponsor), reject=True)
            self.send(self.post_ix(d, book, trader, ticket))
            self.refund(close, ticket, self.sponsor)
        for book in (yes, no):
            self.refund(self.book_close(d, book, self.sponsor), book, self.sponsor)
        self.withdraw(d, buyer, 1, 2)
        self.withdraw(d, seller, 0, 6)


class SignedAuctions(Market):
    def test_config_binding_deposits_and_orders(self):
        self.send(self.configure_ix(), reject=True)
        self.assertEqual(self.collect(), 0)
        self.send(replace(self.collect_ix(), 2, meta(self.reward)), reject=True)
        p = self.propose()
        opening = self.open_decision_ix(p)
        self.send(replace(opening, 2, meta(self.create(328), "w")), reject=True)
        self.send(replace(opening, 6, meta(self.dest)), reject=True)
        self.send(replace(opening, 7, meta(SYSTEM)), reject=True)
        d = self.open_decision(p)
        self.assertEqual(unpack_from("<4Q", self.data(d), 168), (100, 100, 1, 1))
        self.send(self.open_decision_ix(p), reject=True)
        other = self.open_decision(self.propose())
        yes, no = self.open_books(d)
        self.send(self.books_ix(d, self.prepare(26, self.dao), self.prepare(26, self.dao),
                                self.dao), reject=True)
        trader = self.user(2, 7)
        self.send(replace(self.position_ix(d, trader), 0, meta(self.key(), "w")), reject=True)
        pos = self.deposit(d, trader, coin=2)
        self.send(self.position_ix(d, trader), reject=True)
        # Sellers also need USDC before posting. Check account ties on both legs.
        self.send(self.order_ix(d, yes, trader, False, 5, 1), reject=True)
        put = self.move_ix(11, d, trader, 7)
        for index, wrong in ((1, meta(other)), (3, meta(self.alice, "s")),
                             (4, meta(self.dest, "w")), (5, meta(self.escrow, "w")),
                             (6, meta(self.coin)), (7, meta(self.alice))):
            self.send(replace(put, index, wrong), reject=True)
        self.deposit(d, trader, quote=7)
        self.assertEqual(self.balances(trader[1], trader[2], self.escrow, self.cash), (0, 0, 2, 10_007))
        self.send(self.move_ix(13, d, trader), reject=True)
        self.send(self.move_ix(14, d, trader), reject=True)
        self.send(self.seal_ix(d, yes), reject=True)
        self.send(self.finalize_ix(d, p), reject=True)
        ix = self.order_ix(d, yes, trader, True, 5, 1)
        self.send(replace(ix, 3, meta(other)), reject=True)
        self.send(replace(ix, 5, meta(self.alice, "s")), reject=True)
        self.send(ix)
        self.send(ix, reject=True)
        self.send(self.order_ix(d, yes, trader, False, 5, 1), reject=True)
        self.send(self.order_ix(d, no, trader, True, 9, 1), reject=True)
        self.send(self.order_ix(d, no, trader, True, 5, 0), reject=True)
        self.send(self.order_ix(d, no, trader, True, 6, 1), reject=True)
        # The same five atoms cover either principal. Both fee holds are needed.
        self.order(d, no, trader, True, 5, 1)
        self.assertEqual(unpack_from("<6Q", self.data(pos), 88), (5, 5, 0, 0, 2, 2))
        self.assertEqual(self.free_quote(), 9_600)
        self.vm.warp_to_slot(self.word(d, 152))
        self.send(self.order_ix(d, no, trader, True, 1, 1), reject=True)
        self.send(self.finalize_ix(d, p), reject=True)  # opened pair still unprocessed

    def test_direct_quote_surplus_enters_reward_once_alongside_two_holds_and_a_deposit(self):
        p = self.propose()
        d = self.open_decision(p)
        trader = self.user(quote=117)
        self.deposit(d, trader, quote=17)
        self.assertEqual((self.free_quote(), self.word(self.cfg, 312)), (9_800, 217))

        # Send 100 directly by SPL transfer, without a Core fee or a B deposit.
        self.send(Instruction(TOKEN, pack("<BQ", 3, 100), [
            meta(trader[2], "w"), meta(self.cash, "w"), meta(trader[0], "s")]))
        self.assertEqual(self.collect(), 0)
        self.assertEqual(self.free_quote(), 9_900)
        self.start(9_900)
        self.assertEqual(self.collect(), 0)
        self.assertEqual(self.free_quote(), 0)
        self.send(self.start_ix(), reject=True)
        self.send(self.open_decision_ix(self.propose()), reject=True)
        self.assertEqual(unpack_from("<2Q", self.data(d), 168), (100, 100))
        self.assertEqual(self.word(self.position(d, trader), 72), 17)

        # Settle an empty ordinary auction. The missing books void the decision.
        self.vm.warp_to_slot(self.word(self.epoch, 88))
        self.send(self.ix(3, [meta(self.cfg, "w"), meta(self.epoch, "w"), meta(self.reward),
                               meta(self.escrow, "w"), meta(self.coin, "w"), meta(TOKEN)]))
        self.assertEqual((self.free_quote(), self.word(self.cfg, 312)), (9_900, 217))
        self.vm.warp_to_slot(self.word(d, 160))
        self.send(self.finalize_ix(d, p))
        self.assertEqual(self.word(d, 200), VOID)
        self.withdraw(d, trader, coin=0, quote=17)
        self.assertEqual((self.balance(self.cash), self.free_quote()), (10_100, 10_100))

    def test_pass_fifo_burn_and_reward_carry(self):
        p = self.propose()
        d = self.open_decision(p)
        yes, no = self.open_books(d)
        buyer, first, last = self.user(0, 100), self.user(3, 10), self.user(22, 10)
        self.deposit(d, buyer, quote=100)
        self.deposit(d, first, coin=3, quote=10)
        self.deposit(d, last, coin=22, quote=10)
        # Max volume at 5..7. At the lowest tied price the 100-atom
        # budget can buy 20 lots less one virtual lot, after one peer fill.
        orders = [(book, user, self.order(d, book, user, buy, price, lots))
                  for book, user, buy, price, lots in (
                      (yes, buyer, True, 7, 1),
                      (yes, first, False, 5, 3),
                      (yes, last, False, 5, 21),
                      (yes, last, False, 5, 1),
                      (no, buyer, True, 4, 1),
                      (no, first, False, 4, 1))]
        self.assertEqual([self.word(ticket, 96) for _, _, ticket in orders], [0, 0, 3, 24, 0, 0])
        self.seal(d, yes, no)
        self.assertEqual(unpack_from("<4Q", self.data(yes), 104), (5, 1, 19, 95))
        self.assertEqual(unpack_from("<4Q", self.data(no), 104), (4, 1, 0, 0))
        self.assertEqual(unpack_from("<8Q", self.data(d), 232),
                         (5 * PERIOD, 0, 4 * PERIOD, 0, 95, 0, 19, 0))
        self.send(self.seal_ix(d, yes), reject=True)
        self.send(self.combine_ix(d, yes, no), reject=True)
        self.send(self.post_ix(d, *orders[0]), reject=True)
        finish = self.finalize_ix(d, p)
        self.send(replace(finish, 4, meta(self.source, "w")), reject=True)
        self.assertEqual((self.supply(), self.balance(self.escrow)), (10_000, 25))
        self.send(finish)
        self.send(finish, reject=True)
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (PASS, 1, 100))
        self.assertEqual((self.supply(), self.balance(self.escrow)), (9_981, 6))
        self.assertEqual(self.free_quote(), 9_805)
        self.send(self.move_ix(13, d, first), reject=True)
        self.send(self.post_ix(d, no, buyer, orders[0][2]), reject=True)
        self.send(self.post_ix(d, yes, first, orders[0][2]), reject=True)
        # Post in reverse order. The last ticket pays despite no fill. Its
        # predecessor pays ceil(21 * 5 / 100) = 2 despite only 17 fills.
        for order, fee in reversed(list(zip(orders, (1, 1, 2, 1, 1, 1)))):
            free = self.free_quote()
            post = self.post_ix(d, *order)
            self.send(post)
            self.assertEqual(self.word(order[2], 104), 1)
            self.assertEqual(self.free_quote(), free + fee)
            self.send(post, reject=True)
        # Run ordinary Reward while user proceeds and the veto pot still sit
        # in its vault. Only free funds including the seven fees may be bid for.
        free = 9_812
        self.assertEqual(self.balance(self.cash), 10_120)
        self.start(free)
        self.assertEqual(self.word(self.epoch, 56), 10)
        receipt = self.create(120)
        self.send(self.ix(2, [meta(self.cfg), meta(self.epoch, "w"), meta(receipt, "sw"),
                               meta(self.alice, "s"), meta(self.source, "w"), meta(self.escrow, "w"),
                               meta(TOKEN)], pack("<Q", 10)))
        self.vm.warp_to_slot(self.word(self.epoch, 88))
        self.send(self.ix(3, [meta(self.cfg, "w"), meta(self.epoch, "w"), meta(self.reward),
                               meta(self.escrow, "w"), meta(self.coin, "w"), meta(TOKEN)]))
        self.assertEqual((self.supply(), self.balance(self.escrow)), (9_971, 6))
        self.assertEqual(unpack_from("<3Q", self.data(self.cfg), 296), (0, 1, 308 + free // 2))
        self.assertEqual(self.free_quote(), free // 2)
        self.withdraw(d, buyer, coin=1, quote=93)
        self.withdraw(d, first, coin=0, quote=23)
        self.withdraw(d, last, coin=5, quote=92)
        self.assertEqual(self.balances(self.escrow, self.cash), (0, free + 100))
        claim = self.ix(4, [meta(self.cfg, "w"), meta(self.epoch), meta(receipt, "w"),
                            meta(self.alice, "sw"), meta(self.reward), meta(self.cash, "w"),
                            meta(self.dest, "w"), meta(self.quote), meta(TOKEN)])
        self.send(claim)
        self.assertEqual(self.balances(self.dest, self.cash), (free // 2, free // 2 + 100))
        self.assertEqual(self.word(self.cfg, 312), 100)  # still reserved for a veto
        self.assertEqual(self.free_quote(), free // 2)
        self.assertEqual(self.vm.get_balance(receipt) or 0, 0)

    def test_better_limit_precedes_an_earlier_ticket(self):
        p = self.propose()
        d = self.open_decision(p)
        yes, no = self.open_books(d)
        buyer, early, later = self.user(0, 14), self.user(21, 2), self.user(1, 2)
        self.deposit(d, buyer, quote=14)
        self.deposit(d, early, coin=21, quote=2)
        self.deposit(d, later, coin=1, quote=2)
        orders = [(book, user, self.order(d, book, user, buy, price, lots))
                  for book, user, buy, price, lots in (
                      (yes, early, False, 5, 21),
                      (yes, later, False, 4, 1),
                      (yes, buyer, True, 6, 2),
                      (no, buyer, True, 4, 1),
                      (no, later, False, 4, 1))]
        self.seal(d, yes, no)
        self.assertEqual(unpack_from("<4Q", self.data(yes), 104), (5, 2, 19, 95))
        self.send(self.finalize_ix(d, p))
        # Posting the earlier ask first cannot give it the better ask's lot.
        for order in orders:
            self.send(self.post_ix(d, *order))
        self.withdraw(d, early, coin=1, quote=100)
        self.withdraw(d, later, coin=0, quote=5)
        self.withdraw(d, buyer, coin=2, quote=2)
        self.assertEqual((self.supply(), self.free_quote()), (9_981, 9_811))
        self.assertEqual(self.balances(self.escrow, self.cash), (0, 9_911))

    def test_fail_only_the_winning_world_trades(self):
        p = self.propose()
        d = self.open_decision(p)
        yes, no = self.open_books(d)
        buyer, seller = self.user(0, 10), self.user(8, 10)
        self.deposit(d, buyer, quote=10)
        self.deposit(d, seller, coin=8, quote=10)
        orders = [(book, user, self.order(d, book, user, buy, price, lots))
                  for book, user, buy, price, lots in (
                      (yes, buyer, True, 3, 1), (yes, seller, False, 3, 8),
                      (no, buyer, True, 6, 1), (no, seller, False, 6, 2),
                      (no, seller, False, 8, 6))]
        self.seal(d, yes, no)
        self.assertEqual(unpack_from("<4Q", self.data(d), 264), (21, 6, 7, 1))
        self.send(self.finalize_ix(d, p))
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (FAIL, 0, 0))
        self.assertEqual((self.supply(), self.free_quote()), (9_999, 9_994))
        for order in orders:
            self.send(self.post_ix(d, *order))
        self.withdraw(d, buyer, coin=1, quote=2)
        self.withdraw(d, seller, coin=6, quote=20)
        # Only four charges. The 8-atom offer was above the clearing price.
        self.assertEqual(self.free_quote(), 9_998)
        self.assertEqual(self.balances(self.cash, self.escrow), (9_998, 0))

    def test_missing_depth_voids_both_books(self):
        p = self.propose()
        d = self.open_decision(p)
        yes, no = self.open_books(d)
        buyer, seller = self.user(0, 10), self.user(4, 2)
        self.deposit(d, buyer, quote=10)
        self.deposit(d, seller, coin=4, quote=2)
        ticket = self.order(d, yes, buyer, True, 6, 1)
        self.order(d, yes, seller, False, 6, 4)
        self.order(d, no, seller, False, 1, 4)  # Reward alone cannot create signal
        self.seal(d, yes, no)
        self.assertEqual((self.word(yes, 120), self.word(no, 120), self.word(d, 224)), (3, 0, 1))
        self.send(self.finalize_ix(d, p))
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (VOID, 0, 0))
        self.send(self.post_ix(d, yes, buyer, ticket), reject=True)
        self.withdraw(d, seller, coin=4, quote=2)
        self.withdraw(d, buyer, coin=0, quote=10)
        self.assertEqual(self.balances(self.cash, self.escrow), (10_000, 0))
        self.assertEqual((self.free_quote(), self.supply()), (10_000, 10_000))

    def test_expired_approval_returns_both_pots(self):
        p = self.propose()
        d = self.open_decision(p)
        self.paired(d, 6, 5)
        self.vm.warp_to_slot(self.word(d, 160))
        self.send(self.finalize_ix(d, p))
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (VOID, 0, 0))
        self.assertEqual(self.free_quote(), 10_000)


class RepeatedBooks(Market):
    interval = PERIOD // 2

    def cross(self, decision, book, price, asks):
        bid = self.order(decision, book, self.buyer, True, price, 1)
        ask = self.order(decision, book, self.seller, False, price, asks)
        self.orders.extend(((book, self.buyer, bid), (book, self.seller, ask)))

    def first_pair(self):
        proposal = self.propose()
        d = self.open_decision(proposal)
        self.assertEqual(unpack_from("<4Q", self.data(d), 168), (200, 200, 1, 1))
        self.buyer, self.seller = self.user(0, 15), self.user(5, 4)
        self.orders = []
        self.deposit(d, self.buyer, quote=7)
        self.deposit(d, self.seller, coin=3, quote=2)
        yes, no = self.open_books(d)
        self.cross(d, yes, 5, 3)
        self.cross(d, no, 5, 1)
        self.seal(d, yes, no)
        # The first cross has a provisional two-lot burn. No balance moves yet.
        self.assertEqual(unpack_from("<4Q", self.data(d), 264), (10, 0, 2, 0))
        self.assertEqual((self.supply(), self.balance(self.escrow)), (10_000, 3))
        self.assertEqual(self.free_quote(), 9_600)
        self.send(self.combine_ix(d, yes, no), reject=True)
        self.send(self.finalize_ix(d, proposal), reject=True)
        self.send(self.post_ix(d, *self.orders[0]), reject=True)
        self.send(self.move_ix(13, d, self.buyer), reject=True)
        self.send(self.move_ix(14, d, self.seller), reject=True)
        return proposal, d

    def test_cumulative_holds_and_exact_half_tick_advantage(self):
        p, d = self.first_pair()
        yes, no = self.open_books(d)
        # A second bid needs both batches' principal plus three fee holds.
        buyer_pos = self.deposit(d, self.buyer, quote=6)
        self.send(self.order_ix(d, yes, self.buyer, True, 6, 1), reject=True)
        self.deposit(d, self.buyer, quote=1)
        # The first three coins still back PASS. The second ask needs two more.
        seller_pos = self.deposit(d, self.seller, quote=2)
        self.send(self.order_ix(d, yes, self.seller, False, 6, 2), reject=True)
        self.deposit(d, self.seller, coin=2)
        self.cross(d, yes, 6, 2)
        # Principal can be shared between outcomes. The fourth fee cannot.
        self.send(self.order_ix(d, no, self.buyer, True, 5, 1), reject=True)
        self.deposit(d, self.buyer, quote=1)
        self.cross(d, no, 5, 1)
        self.assertEqual(unpack_from("<6Q", self.data(buyer_pos), 88), (11, 10, 0, 0, 4, 4))
        self.assertEqual(unpack_from("<6Q", self.data(seller_pos), 88), (0, 0, 5, 2, 4, 4))
        self.seal(d, yes, no)
        self.assertEqual(unpack_from("<8Q", self.data(d), 232),
                         (11 * self.interval, 0, 10 * self.interval, 0, 16, 0, 3, 0))
        # 5.5 against 5 would tie if the averages were truncated.
        self.send(self.finalize_ix(d, p))
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (PASS, 1, 200))
        self.assertEqual(self.supply(), 9_997)
        for order in reversed(self.orders):
            self.send(self.post_ix(d, *order))
        self.withdraw(d, self.buyer, coin=2, quote=0)
        self.withdraw(d, self.seller, coin=0, quote=27)
        self.assertEqual(self.free_quote(), 9_792)
        self.assertEqual(self.balances(self.cash, self.escrow), (9_992, 0))

    def test_empty_last_book_refunds_prior_batches(self):
        p, d = self.first_pair()
        yes, no = self.open_books(d)
        self.deposit(d, self.buyer, quote=8)
        self.deposit(d, self.seller, coin=2, quote=2)
        self.cross(d, yes, 6, 2)
        self.seal(d, yes, no)
        self.assertEqual((self.word(d, 216), self.word(d, 224), self.word(d, 280)), (2, 1, 3))
        self.send(self.finalize_ix(d, p))
        self.assertEqual((self.word(d, 200), self.data(p)[4], self.word(d, 176)), (VOID, 0, 0))
        for order in self.orders:
            self.send(self.post_ix(d, *order), reject=True)
        self.withdraw(d, self.buyer, coin=0, quote=15)
        self.withdraw(d, self.seller, coin=5, quote=4)
        self.assertEqual((self.supply(), self.free_quote()), (10_000, 10_000))
        self.assertEqual(self.balances(self.cash, self.escrow), (10_000, 0))


class RoundedReserve(Market):
    lot = 3
    pot, veto_pot = 3_001, 3_000

    def test_ceil_atoms_then_ceil_lots(self):
        p = self.propose()
        d = self.open_decision(p)
        # At 1000 ppm these pots reserve 4 and 3 atoms, hence 2 and 1 lots.
        self.assertEqual(unpack_from("<4Q", self.data(d), 168), (3_001, 3_000, 2, 1))
        # Free quote covers another proposal alone, never both budgets.
        self.assertEqual(self.free_quote(), 3_999)
        self.send(self.open_decision_ix(self.propose()), reject=True)
        yes, no = self.open_books(d)
        buyer, seller = self.user(0, 10), self.user(1_800, 49)
        self.deposit(d, buyer, quote=10)
        self.deposit(d, seller, coin=1_800, quote=49)
        orders = []
        for book, price, asks in ((yes, 5, 600), (no, 4, 1)):
            orders.append((book, buyer, self.order(d, book, buyer, True, price, 1)))
            orders.append((book, seller, self.order(d, book, seller, False, price, asks)))
        self.seal(d, yes, no)
        self.assertEqual(unpack_from("<4Q", self.data(yes), 104), (5, 1, 598, 2_990))
        self.send(self.finalize_ix(d, p))
        self.assertEqual(self.supply(), 10_000 - 598 * 3)
        for order in orders:
            self.send(self.post_ix(d, *order))
        self.withdraw(d, buyer, coin=3, quote=3)
        self.withdraw(d, seller, coin=3, quote=3_013)
        self.assertEqual(self.balances(self.escrow, self.cash), (0, 7_043))
        self.assertEqual(self.free_quote(), 4_043)


if __name__ == "__main__":
    unittest.main()
