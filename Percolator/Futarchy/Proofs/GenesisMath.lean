import Percolator.Futarchy.Audit.GenesisMath
import LeanSVM.Verify.QueryUpdate
import Percolator.Futarchy.Proofs.SlotMath

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

open LeanSVM.Verify.DslArithU128

private theorem productNat (a b : UInt64) : magnitude (product a b) = a.toNat * b.toNat :=
  mulHi64_mul_exact a b

theorem genesisStake : GenesisStake := by
  intro locked supply bps
  simp only [requireStake, Scalar.eval_ok_bind, exists_unit, Scalar.eval_ok_require,
    decide_eq_true_eq, UInt64.le_iff_toNat_le, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    show ∀ b : Bool, (!b) = true ↔ ¬b = true from by intro b; cases b <;> decide,
    wideLess, productNat, Nat.not_lt]
  rfl

end Percolator.Futarchy.Proofs
