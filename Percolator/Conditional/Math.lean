import LeanSVM.Verify.DslArithU128Core

/-!
# Conditional price accumulators and the relative veto comparison

Within each decision both books cover the same slots. Their common
duration cancels, so neither division nor a display scale enters the
comparison. The caller checks coverage and positive prices.
-/
set_option autoImplicit false

namespace Percolator.Conditional
open LeanSVM.Verify.DslArithU128 (mulHi64)

structure Wide where
  lo : UInt64
  hi : UInt64

/- Keep the partial products in a small scalar helper. The full veto
   comparison takes eight argument words and must remain inline. -/
@[noinline] def highProduct (x y : UInt64) : UInt64 := mulHi64 x y

@[inline] def scaled (x y : UInt64) : Wide :=
  ⟨x * y, highProduct x y⟩

@[noinline] def gt (a b : Wide) : Bool :=
  b.hi < a.hi || (a.hi == b.hi && b.lo < a.lo)

@[noinline] def carry (old sum : UInt64) : UInt64 := if sum < old then 1 else 0

@[inline] def addWide (a b : Wide) : Wide :=
  let lo := a.lo + b.lo
  ⟨lo, a.hi + b.hi + carry a.lo lo⟩

/-- Exact when the cumulative duration and every tick fit in one word. -/
@[inline] def accumulate (prev : Wide) (price slots : UInt64) : Wide :=
  addWide prev (scaled price slots)

structure Product where
  lo : Wide
  hi : Wide

/-- Each middle sum is at most (B-1)² + (B-1) for B = 2^64.
    The final high pair is at most (B-1)² + 2(B-1) = B²-1. -/
@[inline] def fullProduct (a b : Wide) : Product :=
  let bottom := scaled a.lo b.lo
  let left := addWide (scaled a.lo b.hi) ⟨bottom.hi, 0⟩
  let right := addWide (scaled a.hi b.lo) ⟨left.lo, 0⟩
  let top := addWide (scaled a.hi b.hi) ⟨left.hi, 0⟩
  ⟨⟨bottom.lo, right.lo⟩, addWide top ⟨right.hi, 0⟩⟩

@[inline] def productGt (a b : Product) : Bool :=
  gt a.hi b.hi || (a.hi.hi == b.hi.hi && a.hi.lo == b.hi.lo && gt a.lo b.lo)

/-- p, f are the original PASS and FAIL sums. v, k are REVOKE and KEEP.
    Both comparisons are strict. Any ceiling experiment belongs to the caller. -/
@[inline] def stronger (p f v k : Wide) : Bool :=
  gt v k && productGt (fullProduct v f) (fullProduct p k)

end Percolator.Conditional
