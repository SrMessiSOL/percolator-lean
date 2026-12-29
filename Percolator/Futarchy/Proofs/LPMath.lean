import Percolator.Futarchy.Audit.LPMath

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.LP

private theorem floor_half (a : UInt64) : (a >>> 1).toNat = a.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem retained (a : UInt64) : (a - (a >>> 1)).toNat + (a >>> 1).toNat = a.toNat := by
  have h : (a >>> 1).toNat ≤ a.toNat := by rw [floor_half]; omega
  rw [toNat_sub_eq h, Nat.sub_add_cancel h]

theorem lpAllocation : LPAllocation := by
  intro s spot half minBase minQuote
  simp only [allocate, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    decide_eq_true_eq, gt_iff_lt, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hx, _, hy, _, mx, _, my, rfl, rfl⟩
    exact ⟨hx, hy, mx, my, floor_half _, floor_half _, retained _, retained _, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hx, hy, mx, my, x, y, a, b, f, g, p, q⟩
    have ex := UInt64.toNat_inj.mp (x.trans (floor_half _).symm)
    have ey := UInt64.toNat_inj.mp (y.trans (floor_half _).symm)
    rw [ex] at a hx mx
    rw [ey] at b hy my
    have ea := UInt64.toNat_inj.mp (Nat.add_right_cancel (a.trans (retained _).symm))
    have eb := UInt64.toNat_inj.mp (Nat.add_right_cancel (b.trans (retained _).symm))
    refine ⟨(), hx, (), hy, (), mx, (), my, ?_, ?_⟩
    · rw [← ea, ← eb, ← f, ← g]
    · rw [← ex, ← ey]
      conv => rhs; change Leg.mk half.base half.quote half.baseFees half.quoteFees
      rw [p, q]

private theorem credit_ok (a b c : UInt64) :
    (checkedAdd a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  rw [checkedAdd_eval_ok_iff]
  refine ⟨fun h => h.2.2, fun eq => ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (toNat_add_eq fits).symm), eq⟩

theorem lpRecovery : LPRecovery := by
  intro s pass fail result outcome
  simp only [recover, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    decide_eq_true_eq, ge_iff_le, credit_ok]
  constructor
  · rintro ⟨_, lo, _, hi, _, a, _, b, _, c, _, d, rfl⟩
    have valid : outcome = 1 ∨ outcome = 2 := by
      have lo' : 1 ≤ outcome.toNat := UInt8.le_iff_toNat_le.mp lo
      have hi' : outcome.toNat ≤ 2 := UInt8.le_iff_toNat_le.mp hi
      have : outcome.toNat = 1 ∨ outcome.toNat = 2 := by omega
      exact this.imp (fun h => UInt8.toNat_inj.mp h) (fun h => UInt8.toNat_inj.mp h)
    refine ⟨valid, ?_⟩
    by_cases h : outcome = 1 <;> simp [winner, h] at a b c d ⊢ <;> exact ⟨a, b, c, d⟩
  · rintro ⟨valid, a, b, c, d⟩
    have bounds : 1 ≤ outcome ∧ outcome ≤ 2 := by rcases valid with rfl | rfl <;> decide
    refine ⟨(), bounds.1, (), bounds.2, result.base, ?_, result.quote, ?_,
      result.baseFees, ?_, result.quoteFees, ?_, rfl⟩
    all_goals by_cases h : outcome = 1 <;> simp [winner, h] at a b c d ⊢ <;> assumption

theorem lpRoundTrip : LPRoundTrip := by
  intro s spot half minBase minQuote outcome ok final
  obtain ⟨_, _, _, _, _, _, a, b, f, g, p, q⟩ := (lpAllocation s spot half minBase minQuote).mp ok
  apply (lpRecovery ..).mpr
  exact ⟨final, by simp [a], by simp [b], by simp [f, p], by simp [g, q]⟩

end Percolator.Futarchy.Proofs
