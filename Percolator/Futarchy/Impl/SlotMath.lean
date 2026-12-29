import LeanSVM.Verify.DslArithU128Core

/-! MetaDAO's scaled, clamped observation and wrapping accumulator. The
    caller supplies elapsed time after excluding the oracle's start delay. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Timed
open LeanSVM.Verify.DslArithU128

structure Wide where
  lo : UInt64
  hi : UInt64

structure Oracle where
  observed : Wide
  total : Wide

@[noinline] def choose (b : Bool) (x y : UInt64) : UInt64 := if b then x else y

@[inline] def selectWide (b : Bool) (x y : Wide) : Wide :=
  ⟨choose b x.lo y.lo, choose b x.hi y.hi⟩

@[noinline] def below (x y : Wide) : Bool := x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo)

@[inline] def plus (x y : Wide) : Wide :=
  let lo := x.lo + y.lo
  ⟨lo, x.hi + y.hi + choose (lo < x.lo) 1 0⟩

@[inline] def minus (x y : Wide) : Wide :=
  ⟨x.lo - y.lo, x.hi - y.hi - choose (x.lo < y.lo) 1 0⟩

/-- Divide both limbs in order. The lower quotient fits because its high
    input is the remainder from the first division. The caller checks d > 0. -/
@[noinline] def lowQuotient (hi lo d : UInt64) : UInt64 := divU128Quot hi lo d

@[inline] def divide (x : Wide) (d : UInt64) : Wide :=
  let den := choose (d == 0) 1 d
  ⟨lowQuotient (x.hi % den) x.lo den, x.hi / den⟩

@[inline] def price (base quote : UInt64) : Wide :=
  let scale : UInt64 := 1000000000000
  divide ⟨quote * scale, mulHi64 quote scale⟩ base

/-- Move by the lesser of the raw price distance and the maximum step.
    Taking the distance first avoids overflowing a price bound. -/
@[inline] def clamp (old raw cap : Wide) : Wide :=
  let up := below old raw
  let gap := selectWide up (minus raw old) (minus old raw)
  let edge := selectWide up (plus old cap) (minus old cap)
  selectWide (below cap gap) edge raw

/-- The previous observation earns the full elapsed interval, modulo 2^128. -/
@[inline] def accrue (o : Oracle) (elapsed : UInt64) : Wide :=
  let value := o.observed
  plus o.total ⟨value.lo * elapsed, mulHi64 value.lo elapsed + value.hi * elapsed⟩

@[inline] def tick (o : Oracle) (cap : Wide) (base quote elapsed : UInt64) : Oracle :=
  ⟨clamp o.observed (price base quote) cap, accrue o elapsed⟩

@[inline] def twap (o : Oracle) (elapsed duration : UInt64) : Wide :=
  divide (accrue o elapsed) duration

end Percolator.Futarchy.Timed
