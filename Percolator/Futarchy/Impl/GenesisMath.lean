import LeanSVM.Verify.DslArith

/-! Token quantities and stake thresholds use integer atoms.
    The DSL widens products before division. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-- A fractional minimum requires the next whole COIN atom. -/
@[inline] def requireStake (locked supply bps : UInt64) : Scalar Unit := do
  Scalar.require (supply > 0) Err.invalidArgument
  Scalar.require (bps <= BPS_DENOM) Err.invalidArgument
  let threshold ← bpsCeil supply bps
  Scalar.require (threshold <= locked) Err.invalidArgument

end Percolator.Futarchy.Genesis
