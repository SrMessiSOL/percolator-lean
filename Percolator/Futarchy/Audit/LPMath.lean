import Percolator.Futarchy.Impl.LPMath

/-! Commitments of the DAO liquidity ledger for each possible settlement. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.LP

/-- A launch needs two positive half-reserves meeting the DAO minima. Both outcomes
    use the same allocation. Spot retains the odd atom and all accumulated fees. -/
def LPAllocation : Prop := ∀ (s spot half : Leg) (minBase minQuote : UInt64),
  (allocate s minBase minQuote).eval = .ok (spot, half) ↔
    0 < half.base ∧ 0 < half.quote ∧ minBase ≤ half.base ∧ minQuote ≤ half.quote ∧
    half.base.toNat = s.base.toNat / 2 ∧ half.quote.toNat = s.quote.toNat / 2 ∧
    spot.base.toNat + half.base.toNat = s.base.toNat ∧
    spot.quote.toNat + half.quote.toNat = s.quote.toNat ∧
    spot.baseFees = s.baseFees ∧ spot.quoteFees = s.quoteFees ∧
    half.baseFees = 0 ∧ half.quoteFees = 0

/-- Credit exactly one final branch. Equality over natural numbers rules out
    wraparound of any reserve or fee balance. -/
def LPRecovery : Prop := ∀ (s pass fail result : Leg) (outcome : UInt8),
  let w := if outcome = 1 then pass else fail
  (recover s pass fail outcome).eval = .ok result ↔
    (outcome = 1 ∨ outcome = 2) ∧
    result.base.toNat = s.base.toNat + w.base.toNat ∧
    result.quote.toNat = s.quote.toNat + w.quote.toNat ∧
    result.baseFees.toNat = s.baseFees.toNat + w.baseFees.toNat ∧
    result.quoteFees.toNat = s.quoteFees.toNat + w.quoteFees.toNat

/-- In the absence of trades, either final outcome restores the full original ledger. -/
def LPRoundTrip : Prop := ∀ (s spot half : Leg) (minBase minQuote : UInt64) (outcome : UInt8),
  (allocate s minBase minQuote).eval = .ok (spot, half) →
  (outcome = 1 ∨ outcome = 2) →
  (recover spot half half outcome).eval = .ok s

end Percolator.Futarchy.Audit
