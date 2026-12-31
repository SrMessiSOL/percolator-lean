import Percolator.Conditional.Audit.Veto
import Percolator.Conditional.MathProofs
import Percolator.Conditional.ReserveProofs

/-! # The two fixed veto policies and the exclusive delivery deadline -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Percolator.Conditional.Proofs.Veto
open Percolator.Conditional.Audit.Veto

private theorem equal_iff (a b : Wide) :
    Challenge.equalWide a b = true ↔ value a = value b := by
  simp only [Challenge.equalWide, value, Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj]
  have ha := a.lo.toNat_lt
  have hb := b.lo.toNat_lt
  omega

private theorem high (s : Challenge.State) (grid : OnGrid s) :
    (s.low + s.step * 7).toNat = s.low.toNat + s.step.toNat * 7 := by
  unfold OnGrid at grid
  have span : s.step.toNat * 7 < 2^64 := by omega
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat,
    Nat.mod_eq_of_lt span, Nat.mod_eq_of_lt grid]

theorem comparison : Comparison := by
  intro s grid
  simp only [Challenge.wins, Challenge.verdict, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, stronger_iff, equal_iff, scaled_exact, high s grid]
  exact Iff.rfl

private theorem live (s : Challenge.State) (slot : UInt64) :
    ReserveProofs.voided s.market slot s.clock.slotLimit = false ↔ Valid s slot := by
  simp [ReserveProofs.voided, Valid, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]

theorem decision : Decision := by
  intro sig s slot r grid ok
  change (Close.settle s.market slot s.clock.slotLimit (Challenge.wins s) true).eval = .ok r at ok
  have a := ReserveProofs.accounted ok
  have won : r.outcome = 1 ↔ Valid s slot ∧ Revoke s := by
    rw [a.outcome, ← live, ← comparison s grid]
    cases ReserveProofs.voided s.market slot s.clock.slotLimit <;> cases Challenge.wins s <;> decide
  refine ⟨won, ?_, ?_, ?_⟩
  · rw [Challenge.deliver, Bool.and_eq_true, beq_iff_eq, won]
  · intro invalid
    have void : ReserveProofs.voided s.market slot s.clock.slotLimit = true := by
      cases h : ReserveProofs.voided s.market slot s.clock.slotLimit with
      | false => exact False.elim (invalid ((live s slot).mp h))
      | true => rfl
    rw [a.outcome, a.spend, a.burn, void]
    exact ⟨rfl, rfl, rfl⟩
  · intro late
    exact (ReserveProofs.expired ok late).2.2.2

#print axioms comparison
#print axioms decision
end Percolator.Conditional.Proofs.Veto
