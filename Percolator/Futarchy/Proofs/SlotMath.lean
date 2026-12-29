import Percolator.Futarchy.Audit.SlotMath

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.DslArithU128
open Percolator.Futarchy.Timed Percolator.Futarchy.Audit

private theorem wide_bound (x : Wide) : magnitude x < 2^128 := by
  have hh := x.hi.toNat_lt
  have hl := x.lo.toNat_lt
  unfold magnitude
  omega

private theorem less_iff (x y : Wide) : below x y = true ↔ magnitude x < magnitude y := by
  simp only [below, magnitude, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  have hx := x.lo.toNat_lt
  have hy := y.lo.toNat_lt
  omega

private theorem plus_value (x y : Wide) :
    magnitude (plus x y) = (magnitude x + magnitude y) % 2^128 := by
  have hx := x.lo.toNat_lt
  have hy := y.lo.toNat_lt
  have ha := x.hi.toNat_lt
  have hb := y.hi.toNat_lt
  simp only [plus, magnitude, choose, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  split <;> simp only [UInt64.reduceToNat] <;> omega

private theorem minus_value (x y : Wide) (le : magnitude y ≤ magnitude x) :
    magnitude (minus x y) = magnitude x - magnitude y := by
  have hx := x.lo.toNat_lt
  have hy := y.lo.toNat_lt
  have ha := x.hi.toNat_lt
  have hb := y.hi.toNat_lt
  simp only [minus, magnitude, choose, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at le ⊢
  split <;> simp only [UInt64.reduceToNat] <;> omega

private theorem select_eq (b : Bool) (x y : Wide) :
    selectWide b x y = if b then x else y := by cases b <;> rfl

private theorem clamp_value (x raw cap : Wide) :
    magnitude (clamp x raw cap) = min (magnitude x + magnitude cap) (max (magnitude raw) (magnitude x - magnitude cap)) := by
  simp only [clamp, select_eq, less_iff]
  have hr := wide_bound raw
  by_cases h : magnitude x < magnitude raw
  · rw [ite_eq_left h, ite_eq_left h, minus_value _ _ (Nat.le_of_lt h)]
    split
    · rw [plus_value, Nat.mod_eq_of_lt (by omega)]; omega
    · omega
  · rw [ite_eq_right h, ite_eq_right h, minus_value _ _ (Nat.le_of_not_gt h)]
    split
    · rw [minus_value _ _ (by omega)]; omega
    · omega

private theorem division (x : Wide) (d : UInt64) (pos : 0 < d) :
    magnitude (divide x d) = magnitude x / d.toNat := by
  have hd : 0 < d.toNat := UInt64.lt_iff_toNat_lt.mp pos
  have nz : d ≠ 0 := by
    intro eq
    rw [eq] at hd
    exact Nat.lt_irrefl 0 hd
  have rem : (x.hi % d).toNat < d.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ hd
  simp only [magnitude, divide, choose, beq_iff_eq, ite_eq_right nz, lowQuotient,
    divU128Quot_toNat (x.hi % d) x.lo d rem, UInt64.toNat_div, UInt64.toNat_mod]
  rw [Nat.add_comm, ← Nat.add_mul_div_left _ _ hd]
  rw [← Nat.mul_assoc, Nat.add_right_comm, ← Nat.add_mul, Nat.mod_add_div]

private theorem accrual (o : Oracle) (e : UInt64) :
    magnitude (accrue o e) = (magnitude o.total + magnitude o.observed * e.toNat) % 2^128 := by
  have prod := mulHi64_mul_exact o.observed.lo e
  simp only [accrue, plus_value]
  simp only [magnitude, UInt64.toNat_add, Nat.add_mul, Nat.mul_right_comm o.observed.hi.toNat (2^64) e.toNat]
  simp only [UInt64.toNat_mul] at prod ⊢
  omega

theorem timedTick : TimedTick := by
  intro o cap base quote elapsed
  dsimp only
  intro pos
  refine ⟨?_, accrual o elapsed⟩
  simp only [tick, clamp_value, price, division _ _ pos]
  have hp : magnitude ⟨quote * 1000000000000, mulHi64 quote 1000000000000⟩ =
      quote.toNat * 1000000000000 := mulHi64_mul_exact quote 1000000000000
  rw [hp]

theorem timedAverage : TimedAverage := by
  intro o e d pos
  rw [twap, division _ _ pos, accrual]

end Percolator.Futarchy.Proofs
