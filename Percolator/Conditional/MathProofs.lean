import Percolator.Conditional.Math

/-!
# Exact refinement of the conditional decision arithmetic

All natural numbers in this module are for proofs only. The program imports
Math, whose runtime values contain only 64-bit words and booleans.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Proofs
open LeanSVM.Verify.DslArithU128 (mulHi64_mul_exact)

def value (x : Wide) := x.hi.toNat * 2^64 + x.lo.toNat

def productValue (x : Product) := value x.hi * 2^128 + value x.lo

theorem scaled_exact (x y : UInt64) :
    value (scaled x y) = x.toNat * y.toNat := mulHi64_mul_exact x y

theorem gt_iff (x y : Wide) : gt x y = true ↔ value y < value x := by
  simp only [gt, value, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  have hx := x.lo.toNat_lt
  have hy := y.lo.toNat_lt
  omega

private theorem add_mod (x y : Wide) :
    value (addWide x y) = (value x + value y) % 2^128 := by
  have hx := x.lo.toNat_lt
  have hy := y.lo.toNat_lt
  have ha := x.hi.toNat_lt
  have hb := y.hi.toNat_lt
  simp only [addWide, value, carry, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  split <;> simp only [UInt64.reduceToNat] <;> omega

theorem accumulate_exact (prev : Wide) (price slots : UInt64)
    (fits : value prev + price.toNat * slots.toNat < 2^128) :
    value (accumulate prev price slots) = value prev + price.toNat * slots.toNat := by
  rw [accumulate, add_mod, scaled_exact, Nat.mod_eq_of_lt fits]

private theorem add_digit (x : Wide) (c : UInt64) (fits : value x + c.toNat < 2^128) :
    value (addWide x ⟨c, 0⟩) = value x + c.toNat := by
  have little : value ⟨c, 0⟩ = c.toNat := by simp [value]
  rw [add_mod, little, Nat.mod_eq_of_lt fits]

private theorem upper (x y : UInt64) : value (scaled x y) ≤ (2^64 - 1) * (2^64 - 1) := by
  rw [scaled_exact]
  exact Nat.mul_le_mul (Nat.le_sub_one_of_lt x.toNat_lt) (Nat.le_sub_one_of_lt y.toNat_lt)

private theorem mul_then_add (x y c : UInt64) :
    value (addWide (scaled x y) ⟨c, 0⟩) = x.toNat * y.toNat + c.toNat := by
  have fits : value (scaled x y) + c.toNat < 2^128 := by
    have bound := upper x y
    have digit := c.toNat_lt
    omega
  rw [add_digit _ _ fits, scaled_exact]

private theorem mul_then_add_two (x y c d : UInt64) :
    value (addWide (addWide (scaled x y) ⟨c, 0⟩) ⟨d, 0⟩) =
      x.toNat * y.toNat + c.toNat + d.toNat := by
  have fits : value (addWide (scaled x y) ⟨c, 0⟩) + d.toNat < 2^128 := by
    rw [mul_then_add]
    have bound := upper x y
    rw [scaled_exact] at bound
    have first := c.toNat_lt
    have second := d.toNat_lt
    omega
  rw [add_digit _ _ fits, mul_then_add]

private theorem expand (ah al bh bl : Nat) :
    (ah * 2^64 + al) * (bh * 2^64 + bl) =
      ah * bh * 2^128 + ah * bl * 2^64 + al * bh * 2^64 + al * bl := by
  have high : ah * 2^64 * (bh * 2^64) = ah * bh * 2^128 := by
    rw [show (2^128 : Nat) = 2^64 * 2^64 by decide]
    ac_rfl
  have middle : ah * 2^64 * bl = ah * bl * 2^64 := by ac_rfl
  simp only [Nat.add_mul, Nat.mul_add, high, middle, ← Nat.mul_assoc al bh]
  omega

set_option maxRecDepth 12000 in
private theorem assemble (a b c d : Nat) (bottom left right top : Wide)
    (ha : value bottom = a)
    (hb : value left = b + bottom.hi.toNat)
    (hc : value right = c + left.lo.toNat)
    (hd : value top = d + left.hi.toNat + right.hi.toNat) :
    productValue ⟨⟨bottom.lo, right.lo⟩, top⟩ =
      d * 2^128 + c * 2^64 + b * 2^64 + a := by
  simp only [productValue, value] at ha hb hc hd ⊢
  omega

theorem fullProduct_exact (x y : Wide) :
    productValue (fullProduct x y) = value x * value y := by
  rw [show value x * value y = _ from
    expand x.hi.toNat x.lo.toNat y.hi.toNat y.lo.toNat]
  let bottom := scaled x.lo y.lo
  let left := addWide (scaled x.lo y.hi) ⟨bottom.hi, 0⟩
  let right := addWide (scaled x.hi y.lo) ⟨left.lo, 0⟩
  let top := addWide (scaled x.hi y.hi) ⟨left.hi, 0⟩
  exact assemble _ _ _ _ bottom left right (addWide top ⟨right.hi, 0⟩)
    (scaled_exact x.lo y.lo) (mul_then_add x.lo y.hi bottom.hi)
    (mul_then_add x.hi y.lo left.lo) (mul_then_add_two x.hi y.hi left.hi right.hi)

theorem productGt_iff (x y : Product) :
    productGt x y = true ↔ productValue y < productValue x := by
  have a := x.lo.lo.toNat_lt
  have b := x.lo.hi.toNat_lt
  have c := x.hi.lo.toNat_lt
  have d := y.lo.lo.toNat_lt
  have e := y.lo.hi.toNat_lt
  have f := y.hi.lo.toNat_lt
  simp only [productGt, Bool.or_eq_true, Bool.and_eq_true, gt_iff, beq_iff_eq,
    ← UInt64.toNat_inj, productValue, value]
  omega

theorem stronger_iff (p f v k : Wide) :
    stronger p f v k = true ↔ value k < value v ∧ value p * value k < value v * value f := by
  simp only [stronger, Bool.and_eq_true, gt_iff, productGt_iff, fullProduct_exact]

#print axioms accumulate_exact
#print axioms fullProduct_exact
#print axioms stronger_iff

section Vectors

private def lastWord : UInt64 := 0xffffffffffffffff

theorem carryBoundary :
    (accumulate ⟨lastWord, 0⟩ 1 1).lo = 0 ∧
    (accumulate ⟨lastWord, 0⟩ 1 1).hi = 1 := by decide

theorem allOnesSquare :
    let x : Wide := ⟨lastWord, lastWord⟩
    let p := fullProduct x x
    p.lo.lo = 1 ∧ p.lo.hi = 0 ∧ p.hi.lo = lastWord - 1 ∧ p.hi.hi = lastWord := by
  decide

theorem strictRatio :
    stronger ⟨6, 0⟩ ⟨5, 0⟩ ⟨12, 0⟩ ⟨10, 0⟩ = false ∧
    stronger ⟨6, 0⟩ ⟨5, 0⟩ ⟨13, 0⟩ ⟨10, 0⟩ = true := by decide

theorem nearLimit :
    let n := lastWord
    let p := scaled n (n - 1)
    let f := scaled n (n - 2)
    let v := scaled n n
    stronger p f v p = false ∧ stronger v p p f = true := by decide

end Vectors
end Percolator.Conditional.Proofs
