import LeanSVM.Verify.DslArith
import Percolator.Futarchy.Impl.SlotMath

/-! Token quantities and stake thresholds use integer atoms.
    The DSL widens products before comparison. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128

@[inline] def product (a b : UInt64) : Timed.Wide := ⟨a * b, mulHi64 a b⟩

/-- A fractional minimum requires the next whole COIN atom. -/
@[inline] def requireStake (locked supply bps : UInt64) : Scalar Unit := do
  Scalar.require (supply > 0) Err.invalidArgument
  Scalar.require (bps <= BPS_DENOM) Err.invalidArgument
  Scalar.require (!Timed.below (product locked BPS_DENOM) (product supply bps)) Err.invalidArgument

end Percolator.Futarchy.Genesis
