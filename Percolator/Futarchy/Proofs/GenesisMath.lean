import Percolator.Futarchy.Audit.GenesisMath
import LeanSVM.Verify.QueryUpdate

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

theorem genesisStake : GenesisStake := by
  intro locked supply bps
  simp only [requireStake, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨_, pos, _, le, threshold, calcOk, bound⟩
    have exactNat := (bpsCeil_exact calcOk).2.1
    exact ⟨pos, le, by omega⟩
  · rintro ⟨pos, le, ok⟩
    let need := (supply.toNat * bps.toNat + 9999) / 10000
    have bound : need ≤ locked.toNat := by dsimp [need]; omega
    have fit := Nat.lt_of_le_of_lt bound locked.toNat_lt
    have eq : (UInt64.ofNat need).toNat = need := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit]
    exact ⟨(), pos, (), le, UInt64.ofNat need, (bpsCeil_eval_ok_iff ..).mpr ⟨fit, rfl, eq⟩,
      Nat.le_trans (Nat.le_of_eq eq) bound⟩

end Percolator.Futarchy.Proofs
