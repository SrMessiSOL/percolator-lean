import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Audit.Place
import Percolator.Conditional.Proofs.Post
import Percolator.Conditional.LockProofs

/-! Instruction 16, from a call to the dispatcher to the three accounts read back after it. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Place
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open Percolator.Conditional.Audit.Place

theorem accounts_iff (d : Call) :
    (∀ p ∈ (Orders.placeHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [Orders.placeHandler, Book.account, Book.accountOf, Position.account, Position.accountOf,
    Prepared.accountOf, Session.account, Session.accountOf, Terms.account, Terms.accountOf]
  exact Iff.rfl

theorem read_iff (d : Call) (v : Orders.Submission) :
    Orders.submission.eval d.inputs = .ok v ↔ d.OpenBook ∧ v = d.order := by
  unfold Call.OpenBook
  rw [← d.ix_size_iff 25 (by decide)]
  query_ok [Orders.submission, readDepth, DslPubkeyQuery.readKey, Query.arg,
    Position.q.decision, Position.q.user, Prepared.q.operator, DslPubkeyQuery.pubkeyField, Book.q.decision, Session.q.terms,
    Position.eval_q.cash, Position.eval_q.stock, Position.eval_q.yesCash,
    Position.eval_q.noCash, Position.eval_q.yesCoin, Position.eval_q.noCoin,
    Position.eval_q.fees, Position.eval_q.pending, Position.eval_q.yesBatch,
    Position.eval_q.noBatch, Position.eval_q.yesSide, Position.eval_q.noSide,
    Book.eval_q.totalBid, Book.eval_q.totalAsk, Book.eval_q.world,
    Book.eval_q.batch, Book.eval_q.first, Book.eval_q.endSlot,
    Book.eval_q.closed, Book.eval_q.bid0, Book.eval_q.bid1,
    Book.eval_q.bid2, Book.eval_q.bid3, Book.eval_q.bid4,
    Book.eval_q.bid5, Book.eval_q.bid6, Book.eval_q.bid7,
    Book.eval_q.ask0, Book.eval_q.ask1, Book.eval_q.ask2,
    Book.eval_q.ask3, Book.eval_q.ask4, Book.eval_q.ask5,
    Book.eval_q.ask6, Book.eval_q.ask7, Session.eval_q.outcome,
    Terms.eval_q.low, Terms.eval_q.step, Terms.eval_q.lot,
    Terms.eval_q.feeRate]
  constructor
  · rintro ⟨size, session, user, operator, book, terms, live, active, rfl⟩
    exact ⟨⟨size, session, user, operator, book, terms, live, active⟩, rfl⟩
  · rintro ⟨⟨size, session, user, operator, book, terms, live, active⟩, rfl⟩
    exact ⟨size, session, user, operator, book, terms, live, active, rfl⟩

private theorem wordWitness {n : Nat} (lt : n < 2^64) : ∃ w : UInt64, w.toNat = n :=
  ⟨UInt64.ofNat n, UInt64.toNat_ofNat_of_lt' lt⟩

private theorem increment {a b : UInt64} {n : Nat} (eq : b.toNat = a.toNat + n) :
    ∃ w : UInt64, w.toNat = n := by
  have := b.toNat_lt
  exact wordWitness (by omega)

private theorem buyAmount (buy : Bool) (m : UInt64) :
    (Depth.pick buy m 0).toNat = (if buy then m.toNat else 0) := by
  cases buy <;> rfl

/-- The price, notional and resulting balances bound every checked intermediate.
    In particular, the fee increment and the seller's lots fit because their sums fit. -/
theorem admissible_iff (v : Orders.Submission) (slot : UInt64) :
    (∃ r, (Orders.reserve v slot).eval = .ok r) ↔ Admissible v slot := by
  simp only [Orders.reserve, Orders.sameSide, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Books.sum_ok, Books.sub_ok, Books.product_ok, Post.charge_iff]
  constructor
  · rintro ⟨_, w, args, book, side, b, hb, a, ha, i, hi, p, hp, m, hm, h, hh, f, hf,
      q, hq, s, hs, c, hc, u, hu, cash, stock, n, hn, _⟩
    have price : p.toNat = limitPrice v := by rw [hp, hi, limitPrice]
    have amount : m.toNat = v.lots.toNat * limitPrice v := by rw [hm, price]
    refine ⟨w, args, book, side, price ▸ p.toNat_lt, amount ▸ m.toNat_lt,
      ⟨b, a, bucket v.depth (v.buy == 1) v.tick, q, c, f, n⟩,
      ⟨hb, ha, ?_, ?_, ?_, hn, rfl⟩, ?_, ?_, stock⟩
    · simpa only [buyAmount, amount] using hq
    · simpa only [hs] using hc
    · simpa only [hh, amount] using hf
    · exact Nat.le_trans (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp cash.1) _) (Nat.le_of_eq hu)
    · exact Nat.le_trans (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp cash.2) _) (Nat.le_of_eq hu)
  · rintro ⟨w, args, book, side, price, amount, r, ⟨hb, ha, hq, hc, hf, hn, prior⟩, cash, other, stock⟩
    obtain ⟨p, hp⟩ := wordWitness price
    obtain ⟨m, hm⟩ := wordWitness amount
    obtain ⟨h, hh⟩ := increment hf
    obtain ⟨s, hs⟩ := increment hc
    have cost : m.toNat = v.lots.toNat * p.toNat := by rw [hp, hm]
    unfold limitPrice at hp
    obtain ⟨i, hi⟩ := increment hp
    obtain ⟨u, hu⟩ := wordWitness
      (Nat.lt_of_le_of_lt (Nat.sub_le v.locks.cash.toNat r.fees.toNat) v.locks.cash.toNat_lt)
    refine ⟨r, w, args, book, side, r.totalBid, hb, r.totalAsk, ha, i, hi, p, ?_, m, cost,
      h, ?_, r.fees, ?_, r.quote, ?_, s, hs, r.coins, ?_, u, ?_, ⟨?_, ?_⟩, stock, r.pending, hn, ?_⟩
    · rw [hi, hp]
    · rw [hm, hh]
    · rw [hh, hf]
    · rw [buyAmount, hm, hq]
    · rw [hs, hc]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by omega)
    · exact UInt64.le_iff_toNat_le.mpr (by omega)
    · rw [← prior]

theorem success (d : Call) : d.ok ↔ d.Allowed := by
  rw [OrderSafety.place_iff]
  constructor
  · rintro ⟨_, count, distinct, specs, v, r, read, plan⟩
    obtain ⟨book, rfl⟩ := (read_iff d v).mp read
    exact ⟨count, distinct, (accounts_iff d).mp specs, book, (admissible_iff _ _).mp ⟨r, plan⟩⟩
  · rintro ⟨count, distinct, specs, book, funding⟩
    obtain ⟨r, plan⟩ := (admissible_iff _ _).mpr funding
    exact ⟨Nat.le_of_eq book.1.symm, count, distinct, (accounts_iff d).mpr specs,
      d.order, r, (read_iff d _).mpr ⟨book, rfl⟩, plan⟩

theorem onlyIf : OnlyIf := ⟨OrderSafety.placeExactly, fun d => (success d).mp⟩

theorem works : Works := fun d => (success d).mpr

/-- One list describes the two total fields and all sixteen levels.
    The handler emits it as the concatenation of two lists of puts. -/
def levels (v : Orders.Submission) (r : Orders.Reservation) : List Book.Put :=
  let b := Depth.pick (v.buy == 1) v.lots 0
  let a := Depth.pick (v.buy == 1) 0 v.lots
  [.totalBid r.totalBid, .totalAsk r.totalAsk,
   .bid0 (Depth.increase v.depth.bid0 v.tick 0 b),
   .bid1 (Depth.increase v.depth.bid1 v.tick 1 b),
   .bid2 (Depth.increase v.depth.bid2 v.tick 2 b),
   .bid3 (Depth.increase v.depth.bid3 v.tick 3 b),
   .bid4 (Depth.increase v.depth.bid4 v.tick 4 b),
   .bid5 (Depth.increase v.depth.bid5 v.tick 5 b),
   .bid6 (Depth.increase v.depth.bid6 v.tick 6 b),
   .bid7 (Depth.increase v.depth.bid7 v.tick 7 b),
   .ask0 (Depth.increase v.depth.ask0 v.tick 0 a),
   .ask1 (Depth.increase v.depth.ask1 v.tick 1 a),
   .ask2 (Depth.increase v.depth.ask2 v.tick 2 a),
   .ask3 (Depth.increase v.depth.ask3 v.tick 3 a),
   .ask4 (Depth.increase v.depth.ask4 v.tick 4 a),
   .ask5 (Depth.increase v.depth.ask5 v.tick 5 a),
   .ask6 (Depth.increase v.depth.ask6 v.tick 6 a),
   .ask7 (Depth.increase v.depth.ask7 v.tick 7 a)]

def locks (v : Orders.Submission) (r : Orders.Reservation) : List Position.Put :=
  let l := LockProofs.updated v r
  [.yesCash l.yesCash, .noCash l.noCash, .yesCoin l.yesCoin, .noCoin l.noCoin,
   .fees l.fees, .pending l.pending, .yesBatch l.yesBatch, .noBatch l.noBatch,
   .yesSide l.yesSide, .noSide l.noSide]

def receipt (v : Orders.Submission) (r : Orders.Reservation) : Ticket :=
  ⟨v.bookKey, v.positionKey, v.buy, v.tick, v.lots, r.prior, 0, v.payer⟩

theorem markerAfter (d : Call) (ok : d.ok) : byteArrayReadU32 d.ticket.new.data 0 = Ticket.marker := by
  obtain ⟨_, _, accounts, _⟩ := (success d).mp ok
  obtain ⟨_, _, ⟨_, t⟩, _⟩ := accounts
  obtain ⟨_, v, r, read, _, wrote⟩ := OrderSafety.placeWrote d ok
  obtain ⟨_, rfl⟩ := (read_iff d v).mp read
  have listed : ∀ i : Fin 3, (d.key ((Orders.placeHandler d.c.slot).targets i),
      ((Orders.placeHandler d.c.slot).fields i d.order d.c.slot r).words) ∈
      List.ofFn (fun j => (d.key ((Orders.placeHandler d.c.slot).targets j),
        ((Orders.placeHandler d.c.slot).fields j d.order d.c.slot r).words)) :=
    fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have tick : d.ticket.new.data = DslLifecycle.applyWordsBytes d.ticket.old.data
      (Ticket.init (receipt d.order r)).words :=
    (congrArg ChainAcct.data (d.newData ok wrote (listed 2) List.not_mem_nil t.1 Ticket.readBytes)).trans
      (TypedRecord.afterWrites_eq _ _)
  rw [tick]
  exact Ticket.init_marker _ (receipt d.order r) (Nat.le_of_eq t.2.2.1.symm)

theorem effect : Effect := by
  intro d ok
  obtain ⟨_, _, accounts, _⟩ := (success d).mp ok
  obtain ⟨⟨_, b⟩, ⟨_, p⟩, ⟨_, t⟩, _⟩ := accounts
  obtain ⟨quiet, v, r, read, plan, wrote⟩ := OrderSafety.placeWrote d ok
  obtain ⟨_, rfl⟩ := (read_iff d v).mp read
  have amounts := LockProofs.reserve_ok plan
  have listed : ∀ i : Fin 3, (d.key ((Orders.placeHandler d.c.slot).targets i),
      ((Orders.placeHandler d.c.slot).fields i d.order d.c.slot r).words) ∈
      List.ofFn (fun j => (d.key ((Orders.placeHandler d.c.slot).targets j),
        ((Orders.placeHandler d.c.slot).fields j d.order d.c.slot r).words)) :=
    fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have book : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data
      (Book.set (levels d.order r)).words :=
    (congrArg ChainAcct.data (d.newData ok wrote (listed 0) List.not_mem_nil b.1 Book.readBytes)).trans
      (TypedRecord.afterWrites_eq _ _)
  have pos : d.position.new.data = DslLifecycle.applyWordsBytes d.position.old.data
      (Position.set (locks d.order r)).words :=
    (congrArg ChainAcct.data (d.newData ok wrote (listed 1) List.not_mem_nil p.1 Position.readBytes)).trans
      (TypedRecord.afterWrites_eq _ _)
  have tick : d.ticket.new.data = DslLifecycle.applyWordsBytes d.ticket.old.data
      (Ticket.init (receipt d.order r)).words :=
    (congrArg ChainAcct.data (d.newData ok wrote (listed 2) List.not_mem_nil t.1 Ticket.readBytes)).trans
      (TypedRecord.afterWrites_eq _ _)
  refine ⟨quiet, ?_, d.onlyData ok wrote (listed 0) List.not_mem_nil b.1 Book.readBytes,
    d.onlyData ok wrote (listed 1) List.not_mem_nil p.1 Position.readBytes,
    d.onlyData ok wrote (listed 2) List.not_mem_nil t.1 Ticket.readBytes,
    r, ⟨amounts.bids, amounts.asks, amounts.quote, amounts.coins, amounts.fees, amounts.pending, amounts.fifo⟩,
    ?_, ?_, ?_⟩
  · refine d.onlyChanges wrote (fun _ member => ?_) (fun _ no => nomatch no)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    match i with
    | 0 => exact List.mem_cons_self
    | 1 => exact .tail _ (.head _)
    | 2 => exact .tail _ (.tail _ (.head _))
  · change Book.readBytes d.book.new.data = _
    rw [book]
    exact Book.readBytes_set _ (levels d.order r) (Nat.le_of_eq b.2.2.1.symm)
  · change Position.readBytes d.position.new.data = _
    rw [pos]
    exact Position.readBytes_set _ (locks d.order r) (Nat.le_of_eq p.2.2.1.symm)
  · change Ticket.readBytes d.ticket.new.data = _
    rw [tick]
    exact Ticket.readBytes_init _ (receipt d.order r) (Nat.le_of_eq t.2.2.1.symm)

theorem promises : Promises := ⟨onlyIf, works, effect⟩

end Percolator.Conditional.Proofs.Place

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Place."
