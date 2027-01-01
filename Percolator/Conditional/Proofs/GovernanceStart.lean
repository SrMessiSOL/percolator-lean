import Percolator.Conditional.Audit.GovernanceStart
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs
import Percolator.Reward.Proofs.ScalarFacts

/-! # The original veto hold can be used only within its clock. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceStart
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open Percolator.Conditional.Challenge.Start Percolator.Conditional.Audit.GovernanceStart

private def grant (v : Challenge.Grant) (slot : UInt64) : Scalar Unit := do
  let stop ← Scalar.add slot v.period
  Scalar.require (v.held > 0 && stop == v.stop && stop < v.limit) Challenge.bad

private theorem timely (v : Challenge.Grant) (slot : UInt64) :
    (grant v slot).eval = .ok () ↔ Timely v slot := by
  simp only [grant, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨stop, added, ⟨held, eq⟩, margin⟩
    subst stop
    exact ⟨held, (Percolator.Reward.Proofs.Scalar.add_ok added).1, margin⟩
  · rintro ⟨held, total, margin⟩
    refine ⟨v.stop, ?_, ⟨held, rfl⟩, margin⟩
    have fit : slot.toNat + v.period.toNat < 2 ^ 64 := by
      rw [← total]
      exact v.stop.toNat_lt
    change (if slot.toNat + v.period.toNat < 2 ^ 64 then Except.ok (slot + v.period)
      else .error Err.arithmeticOverflow) = .ok v.stop
    rw [ite_eq_left fit]
    exact congrArg Except.ok (UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit, total]))

private theorem safe (t : UInt64) : (Challenge.start t).toUpdateN.Safe := by
  dsl_safe Challenge.start t

private theorem row : ((21 : UInt8), exactly count
    (Handler.entry Challenge.start getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : openVeto = exactly count
      (Handler.entry Challenge.start getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem meets (d : Call) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Challenge.start d.c.slot) := by
  refine d.quiet_iff Challenge.start Program.dispatch_eq row (safe _)
    (Reads.openVetoBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p member
  simp only [Challenge.start, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

theorem allowed (d : Call) : d.ok ↔ Allowed d := by
  rw [meets]
  constructor
  · rintro ⟨long, n, apart, specs, v, ⟨⟩, read, ok⟩
    exact ⟨long, v, ⟨n, apart, specs, read⟩, (timely _ _).mp ok⟩
  · rintro ⟨long, v, ⟨n, apart, specs, read⟩, time⟩
    exact ⟨long, n, apart, specs, v, (), read, (timely _ _).mpr time⟩

theorem effect : Effect := by
  intro d ok
  obtain ⟨_, v, seen, time⟩ := (allowed d).mp ok
  obtain ⟨_, calls, wrote⟩ := d.quiet_did Challenge.start Program.dispatch_eq row
    (safe _) (Reads.openVetoBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  exact ⟨calls, v, seen, time, wrote v () seen.2.2.2 ((timely _ _).mpr time)⟩

theorem promises : Promises := by
  have n : Attempt.Exactly dispatch 21 count :=
    Attempt.exactlyOf (inner := Handler.entry Challenge.start getClockSlot Err.invalidArgument)
      (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes row) ok
  exact ⟨⟨n, fun d => (allowed d).mp⟩, fun d => (allowed d).mpr, effect⟩

#print axioms promises

end Percolator.Conditional.Proofs.GovernanceStart
