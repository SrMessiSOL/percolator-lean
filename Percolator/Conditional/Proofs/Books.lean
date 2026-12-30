import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Audit.Books
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.Proofs.Records
import Percolator.Conditional.ReadProofs
import Percolator.Conditional.BatchProofs
import Percolator.Conditional.ClearingProofs
import Percolator.Conditional.MathProofs

/-! # The three book instructions, from the dispatcher to the changed accounts -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Books
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CallRecord
open Percolator.Conditional.Batches Percolator.Conditional.Audit.Books

theorem sum_ok (a b r : UInt64) :
    (Scalar.add a b).eval = .ok r ↔ r.toNat = a.toNat + b.toNat := by
  refine ⟨fun h => (Percolator.Reward.Proofs.Scalar.add_ok h).1, fun h => ?_⟩
  have fits : a.toNat + b.toNat < 2^64 := h ▸ r.toNat_lt
  change (if a.toNat + b.toNat < 2^64 then Except.ok (a + b) else .error Err.arithmeticOverflow) = .ok r
  rw [ite_eq_left fits, Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt fits, h]

theorem sub_ok (a b r : UInt64) :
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

theorem product_ok (a b r : UInt64) :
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

open LeanSVM.Verify.MathSpecs in
private theorem residual_ok (a b r : UInt64) :
    (DslArith.satSub a b).eval = .ok r ↔ r.toNat = a.toNat - b.toNat := by
  refine ⟨fun h => DslArith.satSub_exact h, fun h => ?_⟩
  apply (DslArith.satSub_eval_ok_iff a b r).mpr
  exact ⟨UInt64.toNat_inj.mp (h.trans (satSub64_toNat a b).symm), h⟩

/-! ### 15 -/

private theorem openBooksSafe (slot : UInt64) : (Batches.openHandler slot).toUpdateN.Safe := by
  dsl_safe Batches.openHandler slot

private theorem openBooksRow : ((15 : UInt8), exactly Batches.Pair.count
    (Handler.entry Batches.openHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : openBooks = exactly Batches.Pair.count
      (Handler.entry Batches.openHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem openBooksMeets (d : Start) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Batches.openHandler d.c.slot) := by
  refine d.quiet_iff Batches.openHandler Program.dispatch_eq openBooksRow (openBooksSafe _)
    (Reads.openBooksBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p hp
  simp only [Batches.openHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

private theorem openBooksAccounts (d : Start) :
    (∀ p ∈ (Batches.openHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [Batches.openHandler, Book.account, Book.accountOf, Session.account, Session.accountOf,
    Terms.account, Terms.accountOf, unused]
  exact Iff.rfl

theorem openBooksReads (d : Start) (v : Schedule) :
    (Batches.openHandler d.c.slot).read.eval d.inputs = .ok v ↔ d.Ready ∧ d.schedule = v := by
  unfold Start.Ready
  rw [← d.ix_size_iff 1 (by decide)]
  simp only [Batches.openHandler]
  query_ok [Batches.live, Session.q.terms, Session.eval_q.outcome, and_assoc,
    DslPubkeyQuery.readKey, Session.eval_q.first, Session.eval_q.endSlot,
    Session.eval_q.created, Terms.eval_q.batches, Terms.eval_q.interval]
  constructor
  · rintro ⟨size, term, live, rfl⟩
    exact ⟨⟨size, term, live⟩, rfl⟩
  · rintro ⟨⟨size, term, live⟩, rfl⟩
    exact ⟨size, term, live, rfl⟩

theorem openBooksPlan (v : Schedule) (slot : UInt64) (r : Window) :
    ((Batches.openHandler slot).compute v slot).eval = .ok r ↔ NextWindow v slot r := by
  simp only [Batches.openHandler, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit, Bool.and_eq_true, decide_eq_true_eq,
    sum_ok, product_ok]
  exact Iff.rfl

theorem openBooksAllowed (d : Start) : d.ok ↔ d.Allowed := by
  rw [openBooksMeets]
  constructor
  · rintro ⟨_, count, distinct, specs, v, r, read, plan⟩
    obtain ⟨ready, rfl⟩ := (openBooksReads d v).mp read
    exact ⟨count, distinct, (openBooksAccounts d).mp specs, ready, r,
      (openBooksPlan _ d.c.slot r).mp plan⟩
  · rintro ⟨count, distinct, specs, ready, r, plan⟩
    exact ⟨Nat.le_of_eq ready.1.symm, count, distinct, (openBooksAccounts d).mpr specs,
      d.schedule, r, (openBooksReads d _).mpr ⟨ready, rfl⟩, (openBooksPlan _ d.c.slot _).mpr plan⟩

theorem openBooksOnlyIf : Start.OnlyIf :=
  ⟨Attempt.exactlyOf (inner := Handler.entry Batches.openHandler getClockSlot Err.invalidArgument)
     (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes openBooksRow) ok,
   fun d => (openBooksAllowed d).mp⟩

theorem openBooksWorks : Start.Works := fun d => (openBooksAllowed d).mpr

theorem openBooksEffect : Start.Effect := by
  intro d ok
  obtain ⟨_, _, _, specs, v, r, read, plan⟩ := (openBooksMeets d).mp ok
  obtain ⟨_, rfl⟩ := (openBooksReads d v).mp read
  obtain ⟨_, calls, written⟩ := d.quiet_did Batches.openHandler Program.dispatch_eq openBooksRow
    (openBooksSafe _) (Reads.openBooksBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  have wrote := written _ _ read plan
  have ready := (openBooksPlan _ d.c.slot _).mp plan
  have accounts := (openBooksAccounts d).mp specs
  obtain ⟨⟨_, s⟩, _, ⟨_, _, y⟩, _, _, n⟩ := accounts
  let ps : List Session.Put := [.created r.batch]
  change WroteBut d.c d.committed d.pid
    [(d.decision.key, (Session.set ps).words), (d.yes.key, (Book.init (blank d.decision.key r 0)).words),
      (d.no.key, (Book.init (blank d.decision.key r 1)).words)] [] at wrote
  have sn := d.newData ok wrote (i := Batches.Pair.decision) (.head _) List.not_mem_nil s.1 Session.readBytes
  have yn := d.newData ok wrote (i := Batches.Pair.yes) (.tail _ (.head _)) List.not_mem_nil y.1 Book.readBytes
  have nn := d.newData ok wrote (i := Batches.Pair.no) (.tail _ (.tail _ (.head _))) List.not_mem_nil n.1 Book.readBytes
  have yo := d.onlyData ok wrote (i := Batches.Pair.yes) (.tail _ (.head _)) List.not_mem_nil y.1 Book.readBytes
  have no := d.onlyData ok wrote (i := Batches.Pair.no) (.tail _ (.tail _ (.head _))) List.not_mem_nil n.1 Book.readBytes
  have yd : d.yes.new.data = DslLifecycle.applyWordsBytes d.yes.old.data (Book.init (blank d.decision.key r 0)).words :=
    (congrArg ChainAcct.data yn).trans (TypedRecord.afterWrites_eq _ _)
  have nd : d.no.new.data = DslLifecycle.applyWordsBytes d.no.old.data (Book.init (blank d.decision.key r 1)).words :=
    (congrArg ChainAcct.data nn).trans (TypedRecord.afterWrites_eq _ _)
  refine ⟨calls, d.onlyChanges wrote (fun x hx => ?_) (fun _ h => nomatch h),
    d.onlyData ok wrote (i := Batches.Pair.decision) (.head _) List.not_mem_nil s.1 Session.readBytes, yo, no,
    r, ready, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  · have sd : d.decision.new.data = DslLifecycle.applyWordsBytes d.decision.old.data (Session.set ps).words :=
      (congrArg ChainAcct.data sn).trans (TypedRecord.afterWrites_eq _ _)
    change Session.readBytes d.decision.new.data = _
    rw [sd]
    exact Session.readBytes_set _ ps (Nat.le_of_eq s.2.2.1.symm)
  · change Book.readBytes d.yes.new.data = _
    rw [yd]
    exact Book.readBytes_init _ (blank d.decision.key r 0) (Nat.le_of_eq y.2.2.1.symm)
  · change Book.readBytes d.no.new.data = _
    rw [nd]
    exact Book.readBytes_init _ (blank d.decision.key r 1) (Nat.le_of_eq n.2.2.1.symm)
  · refine ⟨?_, ?_, yo.2.2.trans y.2.2.1, ?_⟩
    · rw [yo.2.1]; exact y.1
    · rw [yo.2.1]; exact y.2.1
    · rw [yd]; exact Book.init_marker _ (blank d.decision.key r 0) (Nat.le_of_eq y.2.2.1.symm)
  · refine ⟨?_, ?_, no.2.2.trans n.2.2.1, ?_⟩
    · rw [no.2.1]; exact n.1
    · rw [no.2.1]; exact n.2.1
    · rw [nd]; exact Book.init_marker _ (blank d.decision.key r 1) (Nat.le_of_eq n.2.2.1.symm)
/-! ### 17 -/

private theorem sealBookSafe (slot : UInt64) : (Batches.sealHandler slot).toUpdateN.Safe := by
  dsl_safe Batches.sealHandler slot

private theorem sealBookRow : ((17 : UInt8), exactly Batches.Seal.count
    (Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : sealBook = exactly Batches.Seal.count
      (Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem sealBookMeets (d : SealCall) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Batches.sealHandler d.c.slot) := by
  refine d.quiet_iff Batches.sealHandler Program.dispatch_eq sealBookRow (sealBookSafe _)
    (Reads.sealBookBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p hp
  cases hp

private theorem sealBookAccounts (d : SealCall) :
    (∀ p ∈ (Batches.sealHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [Batches.sealHandler, Book.account, Book.accountOf, Session.account, Session.accountOf,
    Terms.account, Terms.accountOf]
  exact Iff.rfl

theorem sealBookReads (d : SealCall) (v : SealView) :
    (Batches.sealHandler d.c.slot).read.eval d.inputs = .ok v ↔ d.Ready ∧ d.contents = v := by
  unfold SealCall.Ready
  rw [← d.ix_size_iff 1 (by decide)]
  simp only [Batches.sealHandler]
  query_ok [Batches.live, Session.q.terms, Session.eval_q.outcome, and_assoc,
    Book.q.decision, Book.eval_q.closed, readDepth, Book.eval_q.bid0, Book.eval_q.bid1,
    Book.eval_q.bid2, Book.eval_q.bid3, Book.eval_q.bid4, Book.eval_q.bid5, Book.eval_q.bid6,
    Book.eval_q.bid7, Book.eval_q.ask0, Book.eval_q.ask1, Book.eval_q.ask2, Book.eval_q.ask3,
    Book.eval_q.ask4, Book.eval_q.ask5, Book.eval_q.ask6, Book.eval_q.ask7,
    Book.eval_q.endSlot, Terms.eval_q.low, Terms.eval_q.step, Terms.eval_q.depth,
    Session.eval_q.budget, Terms.eval_q.batches, Session.eval_q.virtual]
  constructor
  · rintro ⟨size, term, live, decision, active, rfl⟩
    exact ⟨⟨size, term, live, decision, active⟩, rfl⟩
  · rintro ⟨⟨size, term, live, decision, active⟩, rfl⟩
    exact ⟨size, term, live, decision, active, rfl⟩

theorem sealBookPlan (v : SealView) (slot : UInt64) (r : Sealed) :
    ((Batches.sealHandler slot).compute v slot).eval = .ok r ↔ AtClose v slot r := by
  simp only [Batches.sealHandler, Batches.sealPlan, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    sum_ok, product_ok, sub_ok, residual_ok, minimum_ok]
  exact Iff.rfl

theorem sealBookAllowed (d : SealCall) : d.ok ↔ d.Allowed := by
  rw [sealBookMeets]
  constructor
  · rintro ⟨_, count, distinct, specs, v, r, read, plan⟩
    obtain ⟨ready, rfl⟩ := (sealBookReads d v).mp read
    exact ⟨count, distinct, (sealBookAccounts d).mp specs, ready, r,
      (sealBookPlan _ d.c.slot r).mp plan⟩
  · rintro ⟨count, distinct, specs, ready, r, plan⟩
    exact ⟨Nat.le_of_eq ready.1.symm, count, distinct, (sealBookAccounts d).mpr specs,
      d.contents, r, (sealBookReads d _).mpr ⟨ready, rfl⟩, (sealBookPlan _ d.c.slot _).mpr plan⟩

theorem sealBookOnlyIf : SealCall.OnlyIf :=
  ⟨Attempt.exactlyOf (inner := Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument)
     (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes sealBookRow) ok,
   fun d => (sealBookAllowed d).mp⟩

theorem sealBookWorks : SealCall.Works := fun d => (sealBookAllowed d).mpr

theorem sealBookEffect : SealCall.Effect := by
  intro d ok
  obtain ⟨_, _, _, specs, v, r, read, plan⟩ := (sealBookMeets d).mp ok
  obtain ⟨_, rfl⟩ := (sealBookReads d v).mp read
  obtain ⟨_, calls, written⟩ := d.quiet_did Batches.sealHandler Program.dispatch_eq sealBookRow
    (sealBookSafe _) (Reads.sealBookBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  have wrote := written _ _ read plan
  have ready := (sealBookPlan _ d.c.slot _).mp plan
  have accounts := (sealBookAccounts d).mp specs
  have b := accounts.1.2
  have facts := BatchProofs.seal_ok (v := d.contents) (slot := d.c.slot) (r := r) plan
  let ps : List Book.Put := [.closed 1, .tick r.tick, .price r.price, .volume r.volume, .burn r.burn, .spent r.spent]
  change WroteBut d.c d.committed d.pid [(d.book.key, (Book.set ps).words)] [] at wrote
  have bn := d.newData ok wrote (i := Batches.Seal.book) (.head _) List.not_mem_nil b.1 Book.readBytes
  refine ⟨calls, d.onlyChanges wrote (fun x hx => ?_) (fun _ h => nomatch h),
    d.onlyData ok wrote (i := Batches.Seal.book) (.head _) List.not_mem_nil b.1 Book.readBytes,
    r, ready, ?_, facts.cap, facts.supply, facts.noDepth⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp hx))
  · have data : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data (Book.set ps).words :=
      (congrArg ChainAcct.data bn).trans (TypedRecord.afterWrites_eq _ _)
    change Book.readBytes d.book.new.data = _
    rw [data]
    exact Book.readBytes_set _ ps (Nat.le_of_eq b.2.2.1.symm)
/-! ### 18 -/

private theorem combineBooksSafe (slot : UInt64) : (Batches.combineHandler slot).toUpdateN.Safe := by
  dsl_safe Batches.combineHandler slot

private theorem combineBooksRow : ((18 : UInt8), exactly Batches.Pair.count
    (Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : combineBooks = exactly Batches.Pair.count
      (Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem combineBooksMeets (d : Combine) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Batches.combineHandler d.c.slot) := by
  refine d.quiet_iff Batches.combineHandler Program.dispatch_eq combineBooksRow (combineBooksSafe _)
    (Reads.combineBooksBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p hp
  simp only [Batches.combineHandler, List.mem_singleton] at hp
  subst p
  decide

private theorem combineBooksAccounts (d : Combine) :
    (∀ p ∈ (Batches.combineHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [Batches.combineHandler, Book.account, Book.accountOf, Session.account, Session.accountOf,
    Terms.account, Terms.accountOf]
  exact Iff.rfl

theorem combineBooksReads (d : Combine) (v : CombineView) :
    (Batches.combineHandler d.c.slot).read.eval d.inputs = .ok v ↔ d.Ready ∧ d.pair = v := by
  unfold Combine.Ready
  rw [← d.ix_size_iff 1 (by decide)]
  simp only [Batches.combineHandler]
  query_ok [Batches.live, Session.q.terms, Session.eval_q.outcome, and_assoc,
    Session.eval_q.passLo, Session.eval_q.passHi, Session.eval_q.failLo, Session.eval_q.failHi,
    Session.eval_q.passSpent, Session.eval_q.failSpent, Session.eval_q.passBurn, Session.eval_q.failBurn,
    Session.eval_q.gap, Session.eval_q.combined, Batches.observation, Book.q.decision,
    Book.eval_q.closed, Book.eval_q.world, Book.eval_q.first, Book.eval_q.endSlot,
    Book.eval_q.batch, Book.eval_q.price, Book.eval_q.volume, Book.eval_q.spent, Book.eval_q.burn,
    Terms.eval_q.batches, Terms.eval_q.interval, Terms.eval_q.lot, Terms.eval_q.depth,
    Session.eval_q.budget]
  constructor
  · rintro ⟨size, term, live, yes, yc, yw, no, nc, nw, rfl⟩
    exact ⟨⟨size, term, live, yes, yc, yw, no, nc, nw⟩, rfl⟩
  · rintro ⟨⟨size, term, live, yes, yc, yw, no, nc, nw⟩, rfl⟩
    exact ⟨size, term, live, yes, yc, yw, no, nc, nw, rfl⟩

theorem combineBooksPlan (v : CombineView) (slot : UInt64) (r : Totals) :
    ((Batches.combineHandler slot).compute v slot).eval = .ok r ↔ NextPair v slot r := by
  simp only [Batches.combineHandler, Batches.combinePlan, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    sum_ok, product_ok, sub_ok]
  exact Iff.rfl

theorem combineBooksAllowed (d : Combine) : d.ok ↔ d.Allowed := by
  rw [combineBooksMeets]
  constructor
  · rintro ⟨_, count, distinct, specs, v, r, read, plan⟩
    obtain ⟨ready, rfl⟩ := (combineBooksReads d v).mp read
    exact ⟨count, distinct, (combineBooksAccounts d).mp specs, ready, r,
      (combineBooksPlan _ d.c.slot r).mp plan⟩
  · rintro ⟨count, distinct, specs, ready, r, plan⟩
    exact ⟨Nat.le_of_eq ready.1.symm, count, distinct, (combineBooksAccounts d).mpr specs,
      d.pair, r, (combineBooksReads d _).mpr ⟨ready, rfl⟩, (combineBooksPlan _ d.c.slot _).mpr plan⟩

theorem combineBooksOnlyIf : Combine.OnlyIf :=
  ⟨Attempt.exactlyOf (inner := Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument)
     (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes combineBooksRow) ok,
   fun d => (combineBooksAllowed d).mp⟩

theorem combineBooksWorks : Combine.Works := fun d => (combineBooksAllowed d).mpr

theorem combineBooksEffect : Combine.Effect := by
  intro d ok
  obtain ⟨_, _, _, specs, v, r, read, plan⟩ := (combineBooksMeets d).mp ok
  obtain ⟨_, rfl⟩ := (combineBooksReads d v).mp read
  obtain ⟨_, calls, written⟩ := d.quiet_did Batches.combineHandler Program.dispatch_eq combineBooksRow
    (combineBooksSafe _) (Reads.combineBooksBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  have wrote := written _ _ read plan
  have ready := (combineBooksPlan _ d.c.slot _).mp plan
  have accounts := (combineBooksAccounts d).mp specs
  have s := accounts.1.2
  have facts := BatchProofs.combine_ok (v := d.pair) (slot := d.c.slot) (r := r) plan
  let ps : List Session.Put := [.combined r.combined, .gap r.gap, .passLo r.passSum.lo,
    .passHi r.passSum.hi, .failLo r.failSum.lo, .failHi r.failSum.hi, .passSpent r.passSpent,
    .failSpent r.failSpent, .passBurn r.passBurn, .failBurn r.failBurn]
  change WroteBut d.c d.committed d.pid [(d.decision.key, (Session.set ps).words)] [] at wrote
  have sn := d.newData ok wrote (i := Batches.Pair.decision) (.head _) List.not_mem_nil s.1 Session.readBytes
  refine ⟨calls, d.onlyChanges wrote (fun x hx => ?_) (fun _ h => nomatch h),
    d.onlyData ok wrote (i := Batches.Pair.decision) (.head _) List.not_mem_nil s.1 Session.readBytes,
    r, ready, ?_, facts.nextBatch, UInt64.le_iff_toNat_le.mpr facts.passCap,
    UInt64.le_iff_toNat_le.mpr facts.failCap, facts.passBurn, facts.failBurn⟩
  · exact List.mem_singleton.mpr (congrArg Prod.fst (List.mem_singleton.mp hx))
  · have data : d.decision.new.data = DslLifecycle.applyWordsBytes d.decision.old.data (Session.set ps).words :=
      (congrArg ChainAcct.data sn).trans (TypedRecord.afterWrites_eq _ _)
    change Session.readBytes d.decision.new.data = _
    rw [data]
    exact Session.readBytes_set _ ps (Nat.le_of_eq s.2.2.1.symm)

theorem promises : Promises :=
  ⟨⟨openBooksOnlyIf, openBooksWorks, openBooksEffect⟩,
    ⟨sealBookOnlyIf, sealBookWorks, sealBookEffect⟩,
    combineBooksOnlyIf, combineBooksWorks, combineBooksEffect⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Books."

end Percolator.Conditional.Proofs.Books
