import Std

/-!
# A relative-price analogue of the veto hurdle

The first pair is the approved action's PASS and FAIL prices. The second
is the price conditional on reverting it and the price conditional on
keeping it. Both branches of each pair must use the same units. The
inputs can also be exact weighted sums with a shared denominator per pair.

This experiment compares relative prices. It cannot infer vote counts,
ownership, depth, unanimity or sufficient participation from prices.
-/
set_option autoImplicit false

namespace ConditionalReward.Strength

abbrev Stronger (passPrice failPrice revertPrice keepPrice : Nat) : Prop :=
  keepPrice < revertPrice ∧ passPrice * keepPrice < revertPrice * failPrice

/-- Missing evidence or a zero is distinct from a valid negative decision.
    The caller is responsible for binding the approved price pair to the
    original proposal and checking coverage and depth for both pairs. -/
def comparePairs : Option (Nat × Nat) → Option (Nat × Nat) → Option Bool
  | some (p, f), some (v, k) =>
    if 0 < p ∧ 0 < f ∧ 0 < v ∧ 0 < k then some (decide (Stronger p f v k)) else none
  | _, _ => none

variable {p f v k : Nat}

theorem valid_iff :
    comparePairs (some (p, f)) (some (v, k)) = some true ↔
      (0 < p ∧ 0 < f ∧ 0 < v ∧ 0 < k) ∧ Stronger p f v k := by
  by_cases valid : 0 < p ∧ 0 < f ∧ 0 < v ∧ 0 < k
  · rw [comparePairs, ite_eq_left valid]
    constructor
    · intro h
      exact ⟨valid, of_decide_eq_true (Option.some.inj h)⟩
    · intro h
      exact congrArg some (decide_eq_true h.2)
  · rw [comparePairs, ite_eq_right valid]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (valid h.1)

/-- With positive inputs these are the exact fraction comparisons
    v/(v+k) > 1/2 and v/(v+k) > p/(p+f). The reduced products avoid
    forming the normalized sums or rounding either fraction. -/
theorem normalized (p f v k : Nat) :
    Stronger p f v k ↔ v + k < 2 * v ∧ p * (v + k) < v * (p + f) := by
  unfold Stronger
  rw [Nat.mul_add p v k, Nat.mul_add v p f, Nat.mul_comm p v]
  omega

private theorem cancel {a : Nat} (ha : 0 < a) (x y : Nat) :
    a * x < a * y ↔ x < y := by
  constructor
  · intro h
    by_cases lt : x < y
    · exact lt
    · exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_left a (by omega : y ≤ x))) h)
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h ha

/-- Different price levels or common denominators across the two
    decisions cancel. This does not cover separate branch rounding. -/
theorem scaled {a b : Nat} (ha : 0 < a) (hb : 0 < b) (p f v k : Nat) :
    Stronger (a * p) (a * f) (b * v) (b * k) ↔ Stronger p f v k := by
  have left : a * p * (b * k) = a * b * (p * k) := by ac_rfl
  have right : b * v * (a * f) = a * b * (v * f) := by ac_rfl
  unfold Stronger
  rw [left, right, cancel hb, cancel (Nat.mul_pos ha hb)]

/-- Smallest integer numerator that can meet both strict inequalities
    when the other three inputs stay fixed. No extra percentage is added. -/
theorem least_required (p v k : Nat) (hf : 0 < f) :
    Stronger p f v k ↔ max k (p * k / f) + 1 ≤ v := by
  rw [Stronger, ← Nat.div_lt_iff_lt_mul hf]
  omega

/-- A positive keep price makes an exact normalized share of one
    impossible. Missing or zero keep data cannot stand for unanimity. -/
theorem below_one (hk : 0 < k) (v : Nat) : v < v + k := by omega

/-- If the least favorable combination passes, every admissible actual
    combination passes. The converse need not hold for correlated prices. -/
theorem worst_case {pHigh fLow vLow kHigh : Nat}
    (hp : p ≤ pHigh) (hf : fLow ≤ f) (hv : vLow ≤ v) (hk : k ≤ kHigh)
    (strict : Stronger pHigh fLow vLow kHigh) : Stronger p f v k :=
  ⟨Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le strict.1 hv),
   Nat.lt_of_le_of_lt (Nat.mul_le_mul hp hk)
     (Nat.lt_of_lt_of_le strict.2 (Nat.mul_le_mul hv hf))⟩

/-- Arithmetic bound for *each* cross product. This assumes the factors
    fit already and does not establish the width of a TWAP accumulator. -/
theorem product_width {x y : Nat} (hx : x < 2^128) (hy : y < 2^128) :
    x * y < 2^256 := by
  calc
    x * y ≤ 2^128 * y := Nat.mul_le_mul_right y (Nat.le_of_lt hx)
    _ < 2^128 * 2^128 := Nat.mul_lt_mul_of_pos_left hy (by decide)
    _ = 2^256 := by decide

theorem examples :
    comparePairs none (some (12, 10)) = none ∧
    comparePairs (some (6, 5)) (some (12, 0)) = none ∧
    comparePairs (some (6, 5)) (some (10, 10)) = some false ∧
    comparePairs (some (6, 5)) (some (11, 10)) = some false ∧
    comparePairs (some (6, 5)) (some (12, 10)) = some false ∧
    comparePairs (some (6, 5)) (some (13, 10)) = some true := by decide

#print axioms valid_iff
#print axioms normalized
#print axioms scaled
#print axioms least_required
#print axioms below_one
#print axioms worst_case
#print axioms product_width
#print axioms examples
end ConditionalReward.Strength
