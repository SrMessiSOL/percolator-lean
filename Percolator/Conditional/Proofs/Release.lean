import Percolator.Conditional.Audit.Release
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs
import Percolator.Reward.Proofs.ScalarFacts

/-! # Both release instructions conserve the unused quote -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Release
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open Percolator.Conditional.Audit.Release

private def amount (v : Challenge.Hold) (slot : UInt64) : Scalar UInt64 := do
  Scalar.require (slot >= v.limit && v.held > 0) Challenge.bad
  Scalar.add v.free v.held

private theorem due_iff (v : Challenge.Hold) (slot free : UInt64) :
    (amount v slot).eval = .ok free ↔ Due v slot ∧ free.toNat = v.free.toNat + v.held.toNat := by
  simp only [amount, Scalar.eval_ok_bind, Scalar.eval_ok_require, exists_unit,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨limit, held⟩, added⟩
    have total := Percolator.Reward.Proofs.Scalar.add_ok added
    exact ⟨⟨limit, held, total.2⟩, total.1⟩
  · rintro ⟨⟨limit, held, small⟩, eq⟩
    refine ⟨⟨limit, held⟩, ?_⟩
    change (if v.free.toNat + v.held.toNat < 2 ^ 64 then Except.ok (v.free + v.held)
      else .error Err.arithmeticOverflow) = .ok free
    rw [ite_eq_left small]
    exact congrArg Except.ok (UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt small, eq]))

private theorem meets_iff {n : Nat} {op : UInt8} (d : Attempt dispatch op n)
    (h : ReleaseHandler n) (compute : ∀ v, h.compute v d.c.slot = amount v d.c.slot) :
    (1 ≤ d.ix.size ∧ d.Meets h) ↔ Allowed d h := by
  constructor
  · rintro ⟨long, count, distinct, specs, v, free, read, ok⟩
    rw [compute] at ok
    exact ⟨long, v, ⟨count, distinct, specs, read⟩, ((due_iff _ _ _).mp ok).1⟩
  · rintro ⟨long, v, ⟨count, distinct, specs, read⟩, due⟩
    refine ⟨long, count, distinct, specs, v, v.free + v.held, read, ?_⟩
    rw [compute]
    exact (due_iff _ _ _).mpr ⟨due, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt due.2.2]⟩

private theorem unusedSafe (t : UInt64) : (Challenge.unusedHold t).toUpdateN.Safe := by
  dsl_safe Challenge.unusedHold t

private theorem unusedRow : ((23 : UInt8), exactly Challenge.Unused.count
    (Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : releaseVeto = exactly Challenge.Unused.count
      (Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem unusedMeets (d : Unused) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Challenge.unusedHold d.c.slot) := by
  refine d.quiet_iff Challenge.unusedHold Program.dispatch_eq unusedRow (unusedSafe _)
    (Reads.releaseVetoBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p member
  simp only [Challenge.unusedHold, Challenge.release, List.mem_singleton] at member
  subst p
  decide

theorem unusedAllowed (d : Unused) :
    d.ok ↔ Allowed d (Challenge.unusedHold d.c.slot) := by
  rw [unusedMeets]
  exact meets_iff d _ (fun _ => rfl)

theorem unusedReturned (d : Unused) (ok : d.ok) :
    Returned d (Challenge.unusedHold d.c.slot) Challenge.Unused.decision Challenge.Unused.config := by
  obtain ⟨_, count, distinct, specs, v, free, read, result⟩ := (unusedMeets d).mp ok
  have accounted := (due_iff v d.c.slot free).mp result
  obtain ⟨_, calls, wrote⟩ := d.quiet_did Challenge.unusedHold Program.dispatch_eq unusedRow
    (unusedSafe _) (Reads.releaseVetoBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  exact ⟨calls, v, free, ⟨count, distinct, specs, read⟩, accounted.1, accounted.2, wrote v free read result⟩

private theorem childSafe (t : UInt64) : (Challenge.childHold t).toUpdateN.Safe := by
  dsl_safe Challenge.childHold t

private theorem childRow : ((25 : UInt8), exactly Challenge.Remainder.count
    (Handler.entry Challenge.childHold getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : releaseRemainder = exactly Challenge.Remainder.count
      (Handler.entry Challenge.childHold getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem childMeets (d : Remainder) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Challenge.childHold d.c.slot) := by
  refine d.quiet_iff Challenge.childHold Program.dispatch_eq childRow (childSafe _)
    (Reads.releaseRemainderBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p member
  simp only [Challenge.childHold, Challenge.release, List.mem_singleton] at member
  subst p
  decide

theorem childAllowed (d : Remainder) :
    d.ok ↔ Allowed d (Challenge.childHold d.c.slot) := by
  rw [childMeets]
  exact meets_iff d _ (fun _ => rfl)

theorem childReturned (d : Remainder) (ok : d.ok) :
    Returned d (Challenge.childHold d.c.slot) Challenge.Remainder.decision Challenge.Remainder.config := by
  obtain ⟨_, count, distinct, specs, v, free, read, result⟩ := (childMeets d).mp ok
  have accounted := (due_iff v d.c.slot free).mp result
  obtain ⟨_, calls, wrote⟩ := d.quiet_did Challenge.childHold Program.dispatch_eq childRow
    (childSafe _) (Reads.releaseRemainderBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  exact ⟨calls, v, free, ⟨count, distinct, specs, read⟩, accounted.1, accounted.2, wrote v free read result⟩

theorem promises : Promises := by
  have unusedCount : Attempt.Exactly dispatch 23 Challenge.Unused.count :=
    Attempt.exactlyOf (inner := Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument)
      (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes unusedRow) ok
  have childCount : Attempt.Exactly dispatch 25 Challenge.Remainder.count :=
    Attempt.exactlyOf (inner := Handler.entry Challenge.childHold getClockSlot Err.invalidArgument)
      (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes childRow) ok
  exact ⟨⟨unusedCount, childCount, fun d => (unusedAllowed d).mp, fun d => (childAllowed d).mp⟩,
    ⟨fun d => (unusedAllowed d).mpr, fun d => (childAllowed d).mpr⟩, unusedReturned, childReturned⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Release."

end Percolator.Conditional.Proofs.Release
