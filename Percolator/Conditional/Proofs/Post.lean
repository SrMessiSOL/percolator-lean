import Percolator.Conditional.Audit.Post
import Percolator.Conditional.Proofs.Records
import Percolator.Conditional.Proofs.OrderSafety
import Percolator.Conditional.PostingProofs
import Percolator.Conditional.SettlementWrites

/-! Proofs for the actual conditional dispatcher, from account reads to
    the three records after the transaction. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Post
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.Query
open Percolator.Conditional.Audit.Post
open Percolator.Reward.Rec (Reward)

svm_record_theorems Percolator.Reward.Rec.Reward

theorem specs (d : Call) :
    (∀ p ∈ (Orders.postHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ Records d := by
  spec_facts [Orders.postHandler, Book.account, Book.accountOf, Position.account, Position.accountOf,
    Ticket.account, Ticket.accountOf, Session.account, Session.accountOf, Terms.account, Terms.accountOf,
    Reward.account, Reward.accountOf]
  exact Iff.rfl

theorem reads (d : Call) (v : Orders.Sealed) :
    Orders.sealedRead.eval d.inputs = .ok v ↔ d.ix.size = 1 ∧ Ready d ∧ observed d = v := by
  rw [← d.ix_size_iff 1 (by decide)]
  query_ok [Orders.sealedRead, Ticket.q.position, Ticket.q.book, Position.q.decision, Book.q.decision,
    Session.q.terms, Session.q.reward, Terms.q.reward, Ticket.eval_q.done, Book.eval_q.closed,
    Session.eval_q.outcome, readDepth, Book.eval_q.bid0, Book.eval_q.bid1, Book.eval_q.bid2,
    Book.eval_q.bid3, Book.eval_q.bid4, Book.eval_q.bid5, Book.eval_q.bid6, Book.eval_q.bid7,
    Book.eval_q.ask0, Book.eval_q.ask1, Book.eval_q.ask2, Book.eval_q.ask3, Book.eval_q.ask4,
    Book.eval_q.ask5, Book.eval_q.ask6, Book.eval_q.ask7, Book.eval_q.world, Book.eval_q.price,
    Book.eval_q.tick, Book.eval_q.volume, Book.eval_q.burn, Terms.eval_q.lot, Terms.eval_q.feeRate,
    Ticket.eval_q.buy, Ticket.eval_q.tick, Ticket.eval_q.lots, Ticket.eval_q.prior,
    Position.eval_q.cash, Position.eval_q.stock, Position.eval_q.pending, Reward.eval_q.rollover]
  constructor
  · rintro ⟨len, a, b, c, e, f, g, h, unused, closed, live, value⟩
    exact ⟨len, ⟨a, b, c, e, f, g, h, unused, closed, live⟩, value⟩
  · rintro ⟨len, ⟨a, b, c, e, f, g, h, unused, closed, live⟩, value⟩
    exact ⟨len, a, b, c, e, f, g, h, unused, closed, live, value⟩

private theorem sum_ok (a b r : UInt64) :
    (Scalar.add a b).eval = .ok r ↔ r.toNat = a.toNat + b.toNat := by
  refine ⟨fun h => (Percolator.Reward.Proofs.Scalar.add_ok h).1, fun h => ?_⟩
  have fits : a.toNat + b.toNat < 2^64 := h ▸ r.toNat_lt
  change (if a.toNat + b.toNat < 2^64 then Except.ok (a + b) else .error Err.arithmeticOverflow) = .ok r
  rw [ite_eq_left fits, Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt fits, h]

private theorem sub_ok (a b r : UInt64) :
    (Scalar.sub a b).eval = .ok r ↔ r.toNat + b.toNat = a.toNat := by
  change (if b ≤ a then Except.ok (a - b) else .error Err.arithmeticOverflow) = .ok r ↔ _
  split
  · rename_i le
    have := UInt64.le_iff_toNat_le.mp le
    rw [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ le]
    omega
  · rename_i lt
    constructor
    · intro h
      cases h
    · intro h
      exact (lt (UInt64.le_iff_toNat_le.mpr (by omega))).elim

private theorem product_ok (a b r : UInt64) :
    (Scalar.mulDiv a b 1).eval = .ok r ↔ r.toNat = a.toNat * b.toNat := by
  change (if (1 : UInt64) ≠ 0 ∧ a.toNat * b.toNat / 1 < 2^64 then
    Except.ok (UInt64.ofNat (a.toNat * b.toNat / 1)) else .error Err.arithmeticOverflow) = .ok r ↔ _
  rw [Nat.div_one]
  split
  · rename_i h
    rw [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2]
    exact eq_comm
  · rename_i h
    constructor
    · intro e
      cases e
    · intro e
      exact (h ⟨by decide, e ▸ r.toNat_lt⟩).elim

private theorem charge_iff (a b r : UInt64) :
    (Orders.charge a b).eval = .ok r ↔ r.toNat = (a.toNat * b.toNat + 999999) / 1000000 := by
  refine ⟨fun h => charge_ok h, fun h => ?_⟩
  let q := UInt64.ofNat (a.toNat * b.toNat / 1000000)
  have bound : a.toNat * b.toNat / 1000000 < 2^64 := by have := r.toNat_lt; omega
  have quotient : q.toNat = a.toNat * b.toNat / 1000000 :=
    UInt64.toNat_ofNat_of_lt' bound
  have whole : (a * b = q * 1000000) ↔ a.toNat * b.toNat % 1000000 = 0 := by
    have left : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := UInt64.toNat_mul ..
    have right : (q * 1000000).toNat = q.toNat * 1000000 % 2 ^ 64 := UInt64.toNat_mul ..
    rw [← UInt64.toNat_inj, left, right, quotient]
    generalize a.toNat * b.toNat = n
    omega
  simp only [Orders.charge, Scalar.eval_ok_bind, sum_ok]
  refine ⟨q, ?_, ?_⟩
  · change (if (1000000 : UInt64) ≠ 0 ∧ a.toNat * b.toNat / 1000000 < 2^64 then
      Except.ok q else .error Err.arithmeticOverflow) = .ok q
    rw [ite_eq_left ⟨by decide, bound⟩]
  · simp only [Orders.extra, beq_iff_eq, whole, quotient]
    split <;> simp only [UInt64.reduceToNat] <;> omega

private theorem minimum_ok (a b r : UInt64) :
    (Scalar.min a b).eval = .ok r ↔ r.toNat = Nat.min a.toNat b.toNat := by
  change Except.ok (if a ≤ b then a else b) = Except.ok r ↔ _
  rw [Except.ok.injEq, ← UInt64.toNat_inj]
  split
  · rename_i le
    have left : Nat.min a.toNat b.toNat = a.toNat :=
      Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)
    rw [left]
    exact eq_comm
  · rename_i lt
    have right : Nat.min a.toNat b.toNat = b.toNat :=
      Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun le => lt (UInt64.le_iff_toNat_le.mpr le)))
    rw [right]
    exact eq_comm

theorem plan_iff (v : Orders.Sealed) (slot : UInt64) (r : Orders.Posted) :
    (Orders.settle v slot).eval = .ok r ↔ Audit.Post.Fits v r := by
  simp only [Orders.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, sum_ok, sub_ok, product_ok,
    minimum_ok, charge_iff, Fills.remaining_exact]
  exact Iff.rfl

theorem succeeds (d : Call) : d.ok ↔ Allowed d := by
  rw [OrderSafety.post_iff]
  constructor
  · rintro ⟨_, count, distinct, valid, v, r, read, plan⟩
    obtain ⟨len, ready, rfl⟩ := (reads d v).mp read
    exact ⟨count, len, distinct, (specs d).mp valid, ready, r, (plan_iff _ d.c.slot r).mp plan⟩
  · rintro ⟨count, len, distinct, valid, ready, r, plan⟩
    exact ⟨Nat.le_of_eq len.symm, count, distinct, (specs d).mpr valid, observed d, r,
      (reads d _).mpr ⟨len, ready, rfl⟩, (plan_iff _ d.c.slot r).mpr plan⟩

theorem onlyIf : OnlyIf := ⟨OrderSafety.postExactly, fun d => (succeeds d).mp⟩
theorem works : Works := fun d => (succeeds d).mpr

theorem accounting {v : Orders.Sealed} {r : Orders.Posted} {slot : UInt64}
    (plan : (Orders.settle v slot).eval = .ok r) : Accounting v r := by
  have p := posting plan
  refine ⟨p.pending, p.rollover, p.fee, p.fill, p.buy, p.sell, fun lost => ?_⟩
  have zero : r.fill.toNat = 0 := by
    rw [p.fill]
    simp [executableLots, Depth.pick, lost]
  refine ⟨zero, ?_⟩
  by_cases side : v.buy = 1
  · simpa [spent, quantity, zero, UInt64.toNat_inj] using p.buy side
  · simpa [spent, quantity, zero, UInt64.toNat_inj] using p.sell side

theorem effect : Effect := by
  intro d ok
  obtain ⟨calls, v, r, read, plan, wrote⟩ := OrderSafety.postWrote d ok
  obtain ⟨_, _, rfl⟩ := (reads d v).mp read
  obtain ⟨_, _, _, records, _⟩ := (succeeds d).mp ok
  obtain ⟨_, ⟨_, p⟩, ⟨_, t⟩, _, _, _, c⟩ := records
  let ps : List Position.Put := [.cash r.cash, .stock r.stock, .pending r.pending]
  let ts : List Ticket.Put := [.done 1]
  let cs : List Reward.Put := [.rollover r.rollover]
  change WroteBut d.c d.committed d.pid
    [(d.position.key, (Position.set ps).words), (d.ticket.key, (Ticket.set ts).words),
      (d.config.key, (Reward.set cs).words)] [] at wrote
  have pn := d.newData ok wrote (i := Orders.Post.position) (.head _) List.not_mem_nil p.1 Position.readBytes
  have tn := d.newData ok wrote (i := Orders.Post.ticket) (.tail _ (.head _)) List.not_mem_nil t.1 Ticket.readBytes
  have cn := d.newData ok wrote (i := Orders.Post.config) (.tail _ (.tail _ (.head _))) List.not_mem_nil
    c.1 Reward.readBytes
  refine ⟨calls, d.onlyChanges wrote (fun x hx => ?_) (fun _ no => nomatch no),
    d.onlyData ok wrote (i := Orders.Post.position) (.head _) List.not_mem_nil p.1 Position.readBytes,
    d.onlyData ok wrote (i := Orders.Post.ticket) (.tail _ (.head _)) List.not_mem_nil t.1 Ticket.readBytes,
    d.onlyData ok wrote (i := Orders.Post.config) (.tail _ (.tail _ (.head _))) List.not_mem_nil c.1 Reward.readBytes,
    ?_, r, accounting plan, plan, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  · have data : d.ticket.new.data = DslLifecycle.applyWordsBytes d.ticket.old.data (Ticket.set ts).words :=
      (congrArg ChainAcct.data tn).trans (TypedRecord.afterWrites_eq _ _)
    change Ticket.readBytes d.ticket.new.data = _
    rw [data]
    exact Ticket.readBytes_set _ ts (Nat.le_of_eq t.2.2.1.symm)
  · have data : d.position.new.data = DslLifecycle.applyWordsBytes d.position.old.data (Position.set ps).words :=
      (congrArg ChainAcct.data pn).trans (TypedRecord.afterWrites_eq _ _)
    change Position.readBytes d.position.new.data = _
    rw [data]
    exact Position.readBytes_set _ ps (Nat.le_of_eq p.2.2.1.symm)
  · have data : d.config.new.data = DslLifecycle.applyWordsBytes d.config.old.data (Reward.set cs).words :=
      (congrArg ChainAcct.data cn).trans (TypedRecord.afterWrites_eq _ _)
    change Reward.readBytes d.config.new.data = _
    rw [data]
    exact Reward.readBytes_set _ cs (Nat.le_of_eq c.2.2.1.symm)

theorem promises : Promises := ⟨onlyIf, works, effect⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Post."

end Percolator.Conditional.Proofs.Post
