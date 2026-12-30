import Percolator.Futarchy.Impl.SlotMath

/-! Natural-number specifications for both limbs of the trading oracle. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.Timed

def magnitude (x : Wide) : Nat := x.hi.toNat * 2^64 + x.lo.toNat

/-- The observed price moves toward the scaled pool price by at most the
    configured step, even if old + cap is outside the unsigned range.
    The accumulator weights the old observation over this interval. -/
def TimedTick : Prop := ∀ (o : Oracle) (cap : Wide) (base quote elapsed : UInt64),
  let old := magnitude o.observed
  let raw := quote.toNat * 1000000000000 / base.toNat
  let next := tick o cap base quote elapsed
  0 < base →
    magnitude next.observed = min (old + magnitude cap) (max raw (old - magnitude cap)) ∧
    magnitude next.total = (magnitude o.total + old * elapsed.toNat) % 2^128

/-- Include the last interval before dividing the full 128-bit sum. -/
def TimedAverage : Prop := ∀ (o : Oracle) (elapsed duration : UInt64),
  0 < duration →
    magnitude (twap o elapsed duration) =
      (magnitude o.total + magnitude o.observed * elapsed.toNat) % 2^128 / duration.toNat

end Percolator.Futarchy.Audit
