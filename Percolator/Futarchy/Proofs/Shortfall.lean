import Percolator.Futarchy.Audit.Shortfall
import Percolator.Futarchy.Proofs.FeeAuction

set_option autoImplicit false

namespace Percolator.Futarchy.Seed.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Seed.Audit Percolator.Futarchy.Seed.Shortfall
open Percolator.Reward.Handlers

private theorem credit (a b c : UInt64) :
    (Scalar.add a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  have h := checkedAdd_eval_ok_iff a b Err.arithmeticOverflow c
  refine ⟨fun ok => (h.mp ok).2.2, fun eq => h.mpr ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (toNat_add_eq fits).symm), eq⟩

private theorem debit (a b c : UInt64) :
    (Scalar.sub a b).eval = .ok c ↔ c.toNat + b.toNat = a.toNat := by
  have h := checkedSub_eval_ok_iff a b Err.arithmeticOverflow c
  constructor
  · intro ok
    obtain ⟨le, _, eq⟩ := h.mp ok
    omega
  · intro eq
    have le : b.toNat ≤ a.toNat := by omega
    have rest : c.toNat = a.toNat - b.toNat := by omega
    exact h.mpr ⟨le, UInt64.toNat_inj.mp (rest.trans (toNat_sub_eq le).symm), rest⟩

private theorem ceiling (done : Bool) (goal matched available : UInt64) :
    unreachableGoal done goal matched available = true ↔
      done = true ∧ matched.toNat + available.toNat / 2 < goal.toNat := by
  have half : (available >>> 1).toNat = available.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  simp only [unreachableGoal, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, half]
  unfold fundingGap
  split
  · next lt =>
    have less := UInt64.lt_iff_toNat_lt.mp lt
    rw [toNat_sub_eq (Nat.le_of_lt less)]
    exact and_congr_right fun _ => by omega
  · next ge =>
    have bound := mt UInt64.lt_iff_toNat_lt.mpr ge
    rw [show (0 : UInt64).toNat = 0 from rfl]
    exact and_congr_right fun _ => by omega

theorem shortfallCompute : ShortfallCompute := by
  intro sig slot a released
  change (plan a slot).eval = .ok released ↔ _
  simp only [plan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    credit, debit, ceiling, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨available, sum, _, ⟨done, short⟩, r, release, left, diff, _, enough, rfl⟩
    have fits := available.toNat_lt
    exact ⟨done, by omega, by omega, release, by omega⟩
  · rintro ⟨done, fits, short, sum, enough⟩
    have left : a.pending.toNat ≤ a.balance.toNat := by omega
    refine ⟨a.carry + a.finalFees, toNat_add_eq fits, (), ⟨done, ?_⟩, released, sum,
      a.balance - a.pending, ?_, (), ?_, rfl⟩
    · rw [toNat_add_eq fits]
      exact short
    · rw [toNat_sub_eq left]
      omega
    · rw [toNat_sub_eq left]
      omega

theorem shortfallRefinement : ShortfallRefinement := by
  intro sig slot a released burned
  rw [shortfallCompute sig slot a released]
  unfold abandon
  dsimp only [beforeRetirement]
  by_cases h : a.terminal = true ∧ true = true ∧ a.matched.toNat < a.goal.toNat ∧
      (a.carry.toNat + a.finalFees.toNat) / 2 < a.goal.toNat - a.matched.toNat
  · rw [ite_eq_left h]
    obtain ⟨done, _, lt, gap⟩ := h
    constructor
    · rintro ⟨_, fits, _, eq, rest⟩
      exact ⟨fits, rest, by rw [eq]⟩
    · rintro ⟨fits, rest, model⟩
      have eq := congrArg (fun y : Nat × Book => y.2.rollover) (Option.some.inj model)
      exact ⟨done, fits, by omega, eq.symm, rest⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨done, _, short, _, _⟩
      exact (h ⟨done, rfl, by omega, by omega⟩).elim
    · rintro ⟨_, _, impossible⟩
      contradiction

theorem shortfallOutputs : ShortfallOutputs := by
  intro sig slot released a p
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem activationCovered : ActivationCovered := by
  intro sig slot a
  simp only [activateHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, debit,
    decide_eq_true_eq, gt_iff_lt, ge_iff_le, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨_, goal, _, ready, _, coins, _, base, x, hx, y, hy, z, hz, rest⟩
    exact ⟨goal, ready, coins, base, by omega⟩
  · rintro ⟨goal, ready, coins, base, total⟩
    have le : a.matched.toNat ≤ a.quoteBalance.toNat := by omega
    have next : a.pending.toNat ≤ (a.quoteBalance - a.matched).toNat := by
      rw [toNat_sub_eq le]
      omega
    have last : a.active.toNat ≤ (a.quoteBalance - a.matched - a.pending).toNat := by
      rw [toNat_sub_eq next, toNat_sub_eq le]
      omega
    refine ⟨(), goal, (), ready, (), coins, (), base, a.quoteBalance - a.matched, ?_,
      a.quoteBalance - a.matched - a.pending, ?_, a.quoteBalance - a.matched - a.pending - a.active,
      ?_, ?_⟩
    · rw [toNat_sub_eq le]
      omega
    · rw [toNat_sub_eq next]
      omega
    · rw [toNat_sub_eq last]
      omega
    · rw [toNat_sub_eq last, toNat_sub_eq next, toNat_sub_eq le]
      omega

theorem shortfallOpening : ShortfallOpening := by
  intro a slot goal matched mode done b h
  simp only [roundPlan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    credit, debit] at h
  obtain ⟨available, sum, _, allowed, _, _, opened, used, rest, diff, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.add_comm opened.pot.toNat rest.toNat).trans (diff.trans sum)
  · rintro rfl rfl
    by_contra insufficient
    have impossible := (ceiling true goal matched available).mpr ⟨rfl, by omega⟩
    simp [effectiveGoal, impossible] at allowed
  · intro retired
    have ok : a.rollover.toNat + a.claim.toNat < 2^64 := sum ▸ available.toNat_lt
    have eq := UInt64.toNat_inj.mp (sum.trans (toNat_add_eq ok).symm)
    have off : effectiveGoal goal mode = 0 := by simp [effectiveGoal, retired]
    have enough : ¬ matched < 0 := by omega
    simp only [off, phaseAmount, enough, ↓reduceIte, eq] at used
    exact ⟨opened, used, rfl⟩

theorem shortfallSettlement : ShortfallSettlement := by
  intro sig slot goal mode a b p
  dsimp only
  intro retired
  have off : effectiveGoal goal mode = 0 := by simp [effectiveGoal, retired]
  rw [off]
  constructor
  · change (awardPlan ⟨a, 0, 0, 0⟩ slot).eval = .ok ⟨b, 0, 0⟩ ↔ _
    have zero : ¬(0 : UInt64) < 0 := by decide
    simp only [awardPlan, phaseAmount, zero, ↓reduceIte, Scalar.eval_ok_bind,
      Scalar.eval_ok_pure, credit, debit, UInt64.reduceToNat, Nat.add_zero]
    constructor
    · rintro ⟨result, h, rest, hr, quote, _, coins, _, same⟩
      have e : rest = result.rollover := UInt64.toNat_inj.mp hr
      subst rest
      cases same
      exact h
    · intro h
      exact ⟨b, h, b.rollover, rfl, 0, rfl, 0, rfl, rfl⟩
  · rfl

end Percolator.Futarchy.Seed.Proofs
