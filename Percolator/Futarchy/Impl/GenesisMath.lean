import LeanSVM.Verify.DslArith

/-! Token quantities, weights and stake thresholds use integer atoms.
    The DSL widens products before division. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-- Assign the difference of two cumulative allocations. The caller
    binds the prefix to a fixed interval, independent of claim order. -/
@[inline] def share (amount prior weight total : UInt64) : Scalar UInt64 := do
  let stop ← checkedAdd prior weight
  Scalar.require (stop <= total) Err.invalidArgument
  let left ← mulDivFloor amount prior total
  let right ← mulDivFloor amount stop total
  checkedSub right left

/-- A fractional minimum requires the next whole COIN atom. -/
@[inline] def requireStake (locked supply bps : UInt64) : Scalar Unit := do
  Scalar.require (supply > 0) Err.invalidArgument
  Scalar.require (bps <= BPS_DENOM) Err.invalidArgument
  let threshold ← bpsCeil supply bps
  Scalar.require (threshold <= locked) Err.invalidArgument

end Percolator.Futarchy.Genesis
