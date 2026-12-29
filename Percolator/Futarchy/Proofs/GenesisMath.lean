import Percolator.Futarchy.Audit.GenesisMath
import LeanSVM.Verify.QueryUpdate

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

private theorem part_le (a : Nat) {n d : Nat} (pos : 0 < d) (le : n ≤ d) :
    a * n / d ≤ a := by
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left a le))
    (Nat.le_of_eq (Nat.mul_div_cancel a pos))

private theorem part (a n d : UInt64) (pos : 0 < d.toNat) (le : n.toNat ≤ d.toNat) :
    ∃ r, (mulDivFloor a n d).eval = .ok r ∧ r.toNat = a.toNat * n.toNat / d.toNat := by
  have fit := Nat.lt_of_le_of_lt (part_le a.toNat pos le) a.toNat_lt
  have exactNat := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt fit)
  exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨pos, fit, rfl, exactNat⟩, exactNat⟩

theorem genesisShare : GenesisShare := by
  intro amount prior weight total payout
  simp only [share, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq,
    UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨stop, hs, _, le, left, hl, right, hr, out⟩
    have stopEq := (checkedAdd_exact hs).2.2
    have leftEq := (mulDivFloor_exact hl).2.2.1
    have rightEq := (mulDivFloor_exact hr).2.2.1
    refine ⟨(mulDivFloor_exact hl).1, stopEq ▸ le, ?_⟩
    rw [(checkedSub_exact out).2.2, leftEq, rightEq, stopEq]
  · rintro ⟨pos, le, eq⟩
    have fit := Nat.lt_of_le_of_lt le total.toNat_lt
    have hs := toNat_add_eq fit (a := prior) (b := weight)
    have limit : (prior + weight).toNat ≤ total.toNat := hs ▸ le
    obtain ⟨left, hl, l⟩ := part amount prior total pos (by omega)
    obtain ⟨right, hr, r⟩ := part amount (prior + weight) total pos limit
    rw [hs] at r
    have inc : left.toNat ≤ right.toNat := by
      rw [l, r]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    rw [← l, ← r] at eq
    exact ⟨prior + weight, (checkedAdd_eval_ok_iff ..).mpr ⟨fit, rfl, hs⟩, (), limit,
      left, hl, right, hr, (checkedSub_eval_ok_iff ..).mpr
        ⟨inc, UInt64.toNat_inj.mp (eq.trans (toNat_sub_eq inc).symm), eq⟩⟩

private theorem rounding (a n w d : Nat) (pos : 0 < d) :
    let paid := a * (n + w) / d - a * n / d
    paid * d < a * w + d ∧ a * w < paid * d + d := by
  dsimp only
  rw [Nat.mul_add, Nat.sub_mul]
  have x := Nat.mod_add_div (a * n) d
  have y := Nat.mod_add_div (a * n + a * w) d
  rw [Nat.mul_comm d] at x y
  have rx := Nat.mod_lt (a * n) pos
  have ry := Nat.mod_lt (a * n + a * w) pos
  omega

theorem genesisProportion : GenesisProportion := by
  intro amount prior weight total pos le
  let q := amount.toNat * (prior.toNat + weight.toNat) / total.toNat -
    amount.toNat * prior.toNat / total.toNat
  have fit : q < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.sub_le ..) (part_le amount.toNat pos le)) amount.toNat_lt
  have eq : (UInt64.ofNat q).toNat = q := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit]
  refine ⟨UInt64.ofNat q, (genesisShare ..).mpr ⟨pos, le, eq⟩, ?_⟩
  rw [eq]
  exact rounding _ _ _ _ pos

private theorem suffix (a d : UInt64) (rows : List (UInt64 × UInt64)) (n : UInt64)
    (pos : 0 < d.toNat) (h : fills a d n rows) :
    (rows.map fun r => r.2.toNat).sum + a.toNat * n.toNat / d.toNat = a.toNat := by
  induction rows generalizing n with
  | nil =>
    change n = d at h
    simp [h, Nat.mul_div_cancel _ pos]
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    obtain ⟨paid, rest⟩ := h
    obtain ⟨_, limit, eq⟩ := (genesisShare ..).mp paid
    have last := ih (n + w) rest
    rw [toNat_add_eq (Nat.lt_of_le_of_lt limit d.toNat_lt)] at last
    have inc : a.toNat * n.toNat / d.toNat ≤ a.toNat * (n.toNat + w.toNat) / d.toNat :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    rw [List.map_cons, List.sum_cons]
    dsimp only
    omega

theorem genesisFull : GenesisFull := by
  intro amount total rows pos h
  simpa using suffix amount total rows 0 pos h

theorem genesisStake : GenesisStake := by
  intro locked supply bps
  simp only [requireStake, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨_, pos, _, le, threshold, calcOk, bound⟩
    have exactNat := (bpsCeil_exact calcOk).2.1
    exact ⟨pos, le, by omega⟩
  · rintro ⟨pos, le, ok⟩
    let need := (supply.toNat * bps.toNat + 9999) / 10000
    have bound : need ≤ locked.toNat := by dsimp [need]; omega
    have fit := Nat.lt_of_le_of_lt bound locked.toNat_lt
    have eq : (UInt64.ofNat need).toNat = need := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit]
    exact ⟨(), pos, (), le, UInt64.ofNat need, (bpsCeil_eval_ok_iff ..).mpr ⟨fit, rfl, eq⟩,
      Nat.le_trans (Nat.le_of_eq eq) bound⟩

end Percolator.Futarchy.Proofs
