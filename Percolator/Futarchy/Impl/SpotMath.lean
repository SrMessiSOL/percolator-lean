import LeanSVM.Verify.DslArith

/-! Direct spot swaps in token atoms. The DSL widens each product before division. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Spot
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-- Only this amount enters the pool. The DAO receives the difference, rounded up. -/
@[inline] def netIn (gross bps : UInt64) : Scalar UInt64 := do
  let keep ← checkedSub BPS_DENOM bps
  bpsFloor gross keep

/-- Output for the trader, rounded down. Reject a wrapped or zero denominator. -/
@[inline] def amountOut (x y net : UInt64) : Scalar UInt64 := do
  let afterIn ← checkedAdd x net
  mulDivFloor net y afterIn

end Percolator.Futarchy.Spot
