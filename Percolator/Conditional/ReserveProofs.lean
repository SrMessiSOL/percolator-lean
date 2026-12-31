import Percolator.Conditional.Impl.Veto
import Percolator.Reward.Proofs.ScalarFacts

/-!
# Quote budgets of the conditional Reward handlers

The equations below are in natural numbers. Their hypotheses refer to the
successful checked computations used by the handlers. They account for the
outstanding claims, reserved quote and actual spending. They do not assert the balance
of the SPL vault, which also backs user deposits and ordinary auctions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Percolator.Conditional.ReserveProofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

private theorem sub_ok {p q r : UInt64} (h : (Scalar.sub p q).eval = .ok r) :
    r = p - q ∧ r.toNat + q.toNat = p.toNat := by
  change (if q ≤ p then Except.ok (p - q) else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · next le =>
    cases h
    exact ⟨rfl, by rw [UInt64.toNat_sub_of_le _ _ le, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp le)]⟩
  · cases h

/-- Both holds are the configured totals, debited in the same opening. -/
theorem opened {v : Opening.View} {slot : UInt64} {r : Opening.Plan}
    (h : (Opening.plan v slot).eval = .ok r) :
    r.budget.toNat = v.proposalPot.toNat * v.batches.toNat ∧
    r.held.toNat = v.vetoPot.toNat * v.batches.toNat ∧
    r.committed.toNat = v.committed.toNat + r.budget.toNat + r.held.toNat ∧
    r.committed.toNat + v.active.toNat ≤ v.balance.toNat := by
  simp only [Opening.plan, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    exists_unit, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, budget, hb, held, hh, total, ht,
    committed, hr, covered, hc, fits, _, _, _, _, rfl⟩ := h
  have one : (1 : UInt64).toNat = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one, Nat.div_one] using mulDiv_ok hb
  · simpa only [one, Nat.div_one] using mulDiv_ok hh
  · dsimp only
    constructor
    · rw [(add_ok hr).1, (add_ok ht).1, Nat.add_assoc]
    · rw [← (add_ok hc).1]
      exact UInt64.le_iff_toNat_le.mp fits

def voided (v : Close.View) (slot deadline : UInt64) : Bool :=
  let late := slot >= deadline
  let missing := v.created < v.batches || v.gap != 0
  late || missing

/-- The same checked computation is used at original and veto close. -/
structure Accounted (v : Close.View) (slot deadline : UInt64) (won veto : Bool)
    (r : Close.Result) : Prop where
  balanced : r.committed.toNat + v.budget.toNat + v.veto.toNat =
    v.committed.toNat + r.spend.toNat + r.held.toNat
  released : r.committed.toNat ≤ v.committed.toNat
  within : r.spend.toNat ≤ v.budget.toNat
  outcome : r.outcome = Depth.pick (voided v slot deadline) 3 (Depth.pick won 1 2)
  spend : r.spend = Depth.pick (voided v slot deadline) 0 (Depth.pick won v.yesCost v.noCost)
  burn : r.burn = Depth.pick (voided v slot deadline) 0 (Depth.pick won v.yesBurn v.noBurn)
  hold : r.held = if veto then Depth.pick (slot >= deadline) 0 (v.budget - r.spend)
                 else Depth.pick (r.outcome == 1) v.veto 0

theorem accounted {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    (h : (Close.settle v slot deadline won veto).eval = .ok r) :
    Accounted v slot deadline won veto r := by
  simp only [Close.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    exists_unit] at h
  obtain ⟨_, _, unspent, hu, both, hb, free, hf, remaining, hr, rfl⟩ := h
  have balance := (sub_ok hu).2
  have joined := (add_ok hb).1
  have released := (sub_ok hf).2
  have returned := (sub_ok hr).2
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · cases (sub_ok hu).1
    rfl

/-- A late close, including a veto whose change is already in force,
    pays nobody, burns nothing and frees both reserves immediately. -/
theorem expired {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    (h : (Close.settle v slot deadline won veto).eval = .ok r) (late : slot >= deadline) :
    r.outcome = 3 ∧ r.spend = 0 ∧ r.burn = 0 ∧ r.held = 0 ∧
    r.committed.toNat + v.budget.toNat + v.veto.toNat = v.committed.toNat := by
  have a := accounted h
  have out : r.outcome = 3 := by simp [a.outcome, voided, Depth.pick, late]
  have paid : r.spend = 0 := by simp [a.spend, voided, Depth.pick, late]
  have burn : r.burn = 0 := by simp [a.burn, voided, Depth.pick, late]
  have held : r.held = 0 := by simp [a.hold, out, Depth.pick, late]
  refine ⟨out, paid, burn, held, ?_⟩
  simpa [paid, held] using a.balanced

/-- Before the deadline a void original releases the veto budget.
    A void veto still holds its untouched budget until release. -/
theorem cancelled {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    (h : (Close.settle v slot deadline won veto).eval = .ok r) (early : ¬ slot >= deadline)
    (cancel : voided v slot deadline = true) :
    r.outcome = 3 ∧ r.spend = 0 ∧ r.burn = 0 ∧ r.held = (if veto then v.budget else 0) := by
  have a := accounted h
  have out : r.outcome = 3 := by rw [a.outcome, cancel]; rfl
  have paid : r.spend = 0 := by rw [a.spend, cancel]; rfl
  have burn : r.burn = 0 := by rw [a.burn, cancel]; rfl
  refine ⟨out, paid, burn, ?_⟩
  simp [a.hold, out, paid, early, Depth.pick]

/-- The parent hold becomes exactly the child's budget. The original
    account consumes its single veto opportunity and clears that hold. -/
theorem transfer (v : Challenge.Grant) (now slot : UInt64) :
    (Challenge.start now).fields 0 v slot () =
      Opening.initSession v.termsKey v.configKey v.proposalKey v.parent v.number slot v.stop
        v.limit v.held 0 v.virtual 0 ∧
    (Challenge.start now).fields 1 v slot () = Session.set [.vetoHeld 0, .used 1] :=
  ⟨rfl, rfl⟩

/-- Either release instruction requires an elapsed deadline and a positive
    hold, then returns that exact hold to Reward's available balance. -/
theorem released {v : Challenge.Hold} {now slot free : UInt64}
    (h : ((Challenge.unusedHold now).compute v slot).eval = .ok free ∨
         ((Challenge.childHold now).compute v slot).eval = .ok free) :
    slot >= v.limit ∧ v.held > 0 ∧ free.toNat + v.held.toNat = v.committed.toNat := by
  have ok : ((do
      Scalar.require (slot >= v.limit && v.held > 0) Challenge.bad
      Scalar.sub v.committed v.held : Scalar UInt64)).eval = .ok free :=
    h.elim (fun a => a) (fun a => a)
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, exists_unit,
    Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1, ok.1.2, (sub_ok ok.2).2⟩

theorem releaseWrites (v : Challenge.Hold) (now slot free : UInt64) :
    (Challenge.unusedHold now).fields 0 v slot free = Session.set [.vetoHeld 0] ∧
    (Challenge.childHold now).fields 0 v slot free = Session.set [.vetoHeld 0] ∧
    (Challenge.unusedHold now).fields 1 v slot free = Writes.put 312 free .nil ∧
    (Challenge.childHold now).fields 1 v slot free = Writes.put 312 free .nil :=
  ⟨rfl, rfl, rfl, rfl⟩

end Percolator.Conditional.ReserveProofs
