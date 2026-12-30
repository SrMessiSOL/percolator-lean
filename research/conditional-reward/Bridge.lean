import Cap
import Percolator.Reward.Proofs.SettleEpochChecks

/-!
A narrow comparison with a successful upstream Reward settlement plan.
This relates amounts only. It grants no right to change an existing receipt.
-/

set_option autoImplicit false
open Percolator.Reward.Handlers Percolator.Reward.Proofs.SettleEpoch
namespace ConditionalReward.Cap

theorem against_settlePlan {a : SettleRead} {slot : UInt64} {b : SettlePlan}
    (settled : (settlePlan a slot).eval = .ok b)
    {p : Nat} (price : 0 < p)
    (limit : a.total.toNat ≤ demand a.pot.toNat a.virtBids.toNat p) :
    p * a.total.toNat ≤ b.paid.toNat ∧
    b.rollover.toNat + p * a.total.toNat ≤ a.rollover.toNat + a.pot.toNat := by
  have spec := priced settled
  have bound := pay_le_reward price limit
  rw [← spec.paid] at bound
  have carry := spec.rollover
  exact ⟨bound, by omega⟩

#print axioms against_settlePlan
end ConditionalReward.Cap
