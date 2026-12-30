import Std

/-!
# Conditional purchase limit

Here p is an integer quote price per base lot. The upper bound is a
comparison against Reward with exactly the same pot, virtual bids and
purchased lots. It does not assume Reward itself settles at p.
-/
set_option autoImplicit false
namespace ConditionalReward.Cap

def demand (pot virt p : Nat) : Nat := pot / p - virt

theorem pay_le_reward {pot virt p r : Nat} (price : 0 < p)
    (limit : r ≤ demand pot virt p) :
    p * r ≤ pot * r / (r + virt) := by
  by_cases empty : r = 0
  · simp [empty]
  unfold demand at limit
  have enough : r + virt ≤ pot / p := by omega
  have cost := (Nat.le_div_iff_mul_le price).mp enough
  apply (Nat.le_div_iff_mul_le (show 0 < r + virt by omega)).mpr
  calc
    p * r * (r + virt) = (r + virt) * p * r := (Nat.mul_comm _ _).trans
      (Nat.mul_assoc _ _ _).symm
    _ ≤ pot * r := Nat.mul_le_mul_right _ cost

theorem affordable {pot virt p r : Nat} (price : 0 < p)
    (limit : r ≤ demand pot virt p) : p * r ≤ pot := by
  unfold demand at limit
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le price).mp
  exact Nat.le_trans limit (Nat.sub_le _ _)

theorem strictlyDifferent :
    400 ≤ demand 120000 1200 50 ∧
    50 * 400 = 20000 ∧ 120000 * 400 / (400 + 1200) = 30000 := by decide

#print axioms pay_le_reward
#print axioms affordable
end ConditionalReward.Cap
