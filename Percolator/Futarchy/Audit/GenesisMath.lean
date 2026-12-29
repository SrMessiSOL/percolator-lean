import Percolator.Futarchy.Impl.GenesisMath

/-! A complete set of contiguous weights assigns every atom exactly once. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.Genesis

/-- The checked calculation succeeds exactly on valid weight intervals,
    with the full-width floor difference as the payout. -/
def GenesisShare : Prop := ∀ (amount prior weight total payout : UInt64),
  (share amount prior weight total).eval = .ok payout ↔
    0 < total.toNat ∧ prior.toNat + weight.toNat ≤ total.toNat ∧
    payout.toNat = amount.toNat * (prior.toNat + weight.toNat) / total.toNat -
      amount.toNat * prior.toNat / total.toNat

/-- Each valid interval has a payout. Its distance from the exact
    proportional entitlement is strictly less than one atom. -/
def GenesisProportion : Prop := ∀ (amount prior weight total : UInt64),
  0 < total.toNat → prior.toNat + weight.toNat ≤ total.toNat →
    ∃ payout, (share amount prior weight total).eval = .ok payout ∧
      payout.toNat * total.toNat < amount.toNat * weight.toNat + total.toNat ∧
      amount.toNat * weight.toNat < payout.toNat * total.toNat + total.toNat

/-- In prefix order each row is a weight and the actual checked payout.
    A complete schedule has no gaps and ends at exactly the total weight. -/
def fills (amount total prior : UInt64) : List (UInt64 × UInt64) → Prop
  | [] => prior = total
  | (weight, payout) :: rest =>
    (share amount prior weight total).eval = .ok payout ∧
    fills amount total (prior + weight) rest

/-- Any complete schedule, including the rounding atoms, distributes
    exactly the originally specified amount. -/
def GenesisFull : Prop := ∀ (amount total : UInt64) (rows : List (UInt64 × UInt64)),
  0 < total.toNat → fills amount total 0 rows →
    (rows.map fun r => r.2.toNat).sum = amount.toNat

/-- Multiplication in natural numbers specifies the exact inclusive
    minimum, even when the cross-products exceed one machine word. -/
def GenesisStake : Prop := ∀ (locked supply bps : UInt64),
  (requireStake locked supply bps).eval = .ok () ↔
    0 < supply.toNat ∧ bps.toNat ≤ 10000 ∧
    supply.toNat * bps.toNat ≤ locked.toNat * 10000

end Percolator.Futarchy.Audit
