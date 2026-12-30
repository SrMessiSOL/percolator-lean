import Percolator.Governance.Proofs.Decide
import Strength

/-!
# What the original coin veto measures

This file relates the existing UInt64 predicate to exact integer comparisons.
It studies the majority check in isolation. A successful on-chain cancellation
also needs the correct proposal, accounts, timing and pending action.
-/
set_option autoImplicit false

open Percolator.GovernanceModule
open Percolator.Governance.Proofs.Decide (veto_majority)

namespace ConditionalReward.NativeVeto

/-- In a bounded ballot the exceptional case means every coin voted yes.
    The larger of the veto snapshot and live supply is the denominator.
    The original proposal contributes its absolute yes count. -/
theorem bounded_ballot (yes snapshot live oldYes : UInt64)
    (valid : yes.toNat ≤ max snapshot.toNat live.toNat) :
    strictVetoMajority yes snapshot live oldYes = true ↔
      0 < max snapshot.toNat live.toNat ∧
      max snapshot.toNat live.toNat < 2 * yes.toNat ∧
      (oldYes.toNat < yes.toNat ∨ yes.toNat = max snapshot.toNat live.toNat) := by
  rw [veto_majority, UInt64.lt_iff_toNat_lt]
  omega

/-- Fractional comparison for analysis, with the same unanimity exception. -/
def ByShare (yes total oldYes oldTotal : Nat) : Prop :=
  0 < total ∧ total < 2 * yes ∧ (oldYes * total < yes * oldTotal ∨ yes = total)

/-- Feeding the two price pairs to the *fractional* criterion in the
    direction discussed in upstream issue 456 yields the relative price
    comparison. With a positive KEEP quote, unanimity is impossible.
    This is an algebraic map, not an identification of prices with votes. -/
theorem share_analogue (p f v k : Nat) (keep : 0 < k) :
    ByShare v (v + k) p (p + f) ↔ Strength.Stronger p f v k := by
  rw [ByShare, Strength.normalized]
  omega

/-- With the same positive denominator, comparing support fractions and
    comparing raw votes give identical answers. -/
theorem same_denominator (yes snapshot live oldYes : UInt64)
    (valid : yes.toNat ≤ max snapshot.toNat live.toNat)
    (positive : 0 < max snapshot.toNat live.toNat) :
    strictVetoMajority yes snapshot live oldYes = true ↔
    ByShare yes.toNat (max snapshot.toNat live.toNat)
      oldYes.toNat (max snapshot.toNat live.toNat) := by
  let den := max snapshot.toNat live.toNat
  have scale : oldYes.toNat * den < yes.toNat * den ↔ oldYes.toNat < yes.toNat := by
    constructor
    · intro lt
      by_cases h : oldYes.toNat < yes.toNat
      · exact h
      · have le := Nat.mul_le_mul_right den (show yes.toNat ≤ oldYes.toNat by omega)
        exact False.elim (Nat.not_lt_of_ge le lt)
    · intro h
      exact Nat.mul_lt_mul_of_pos_right h positive
  rw [bounded_ballot yes snapshot live oldYes valid, ByShare, scale]

/-- Supply falls between the original vote and the veto snapshot.
    52 of 80 beats 60 of 100 as a share but misses the raw count. -/
theorem lower_supply :
    strictMajority 60 100 100 = true ∧
    strictVetoMajority 52 80 80 60 = false ∧ ByShare 52 80 60 100 := by
  unfold ByShare
  decide

/-- Conversely, after issuance, 78 of 150 beats 60 votes with only 52%. -/
theorem higher_supply :
    strictMajority 60 100 100 = true ∧
    strictVetoMajority 78 150 150 60 = true ∧ ¬ByShare 78 150 60 100 := by
  unfold ByShare
  decide

/-- The same original support and same veto fraction can produce opposite
    verdicts. Thus any rule that only sees these two shares loses information. -/
theorem shares_insufficient :
    (52 : Nat) * 100 = 65 * 80 ∧
    strictVetoMajority 52 80 80 60 ≠ strictVetoMajority 65 100 100 60 := by
  decide

theorem unanimity_and_ties :
    strictVetoMajority 60 100 100 60 = false ∧
    strictVetoMajority 61 100 100 60 = true ∧
    strictVetoMajority 100 100 100 100 = true ∧
    strictVetoMajority 0 0 0 0 = false := by
  decide

#print axioms bounded_ballot
#print axioms share_analogue
#print axioms same_denominator
#print axioms lower_supply
#print axioms higher_supply
#print axioms shares_insufficient
#print axioms unanimity_and_ties
end ConditionalReward.NativeVeto
