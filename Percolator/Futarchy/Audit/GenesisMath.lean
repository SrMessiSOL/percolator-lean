import Percolator.Futarchy.Impl.GenesisMath

/-! The admission threshold is exact for fractional atom requirements. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.Genesis

/-- Multiplication in natural numbers specifies the exact inclusive
    minimum, even when the cross-products exceed one machine word. -/
def GenesisStake : Prop := ∀ (locked supply bps : UInt64),
  (requireStake locked supply bps).eval = .ok () ↔
    0 < supply.toNat ∧ bps.toNat ≤ 10000 ∧
    supply.toNat * bps.toNat ≤ locked.toNat * 10000

end Percolator.Futarchy.Audit
