import Percolator.Futarchy.Audit.ClaimMath

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.Claims

private theorem deposit_ok (a b c : UInt64) :
    (checkedAdd a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  rw [checkedAdd_eval_ok_iff]
  refine ⟨fun h => h.2.2, fun eq => ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (toNat_add_eq fits).symm), eq⟩

private theorem release_ok (a b c : UInt64) :
    (checkedSub a b).eval = .ok c ↔ c.toNat + b.toNat = a.toNat := by
  rw [checkedSub_eval_ok_iff]
  constructor
  · rintro ⟨le, _, eq⟩
    omega
  · intro eq
    have le : b.toNat ≤ a.toNat := by omega
    have diff : c.toNat = a.toNat - b.toNat := by omega
    exact ⟨le, UInt64.toNat_inj.mp (diff.trans (toNat_sub_eq le).symm), diff⟩

theorem splitPair : SplitPair := by
  intro v t
  cases t
  simp [plan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    deposit_ok, and_assoc]
  intro _ _
  constructor
  · rintro ⟨_, h, rfl, rfl, rfl, rfl⟩
    exact ⟨h, rfl, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨_, h, rfl, rfl, rfl, rfl⟩

theorem mergePair : MergePair := by
  intro v t
  cases t
  simp [plan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    release_ok, and_assoc]
  intro _ _ _ _
  constructor
  · rintro ⟨_, h, rfl, rfl, rfl, rfl⟩
    exact ⟨h, rfl, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨_, h, rfl, rfl, rfl, rfl⟩

theorem redeemWinner : RedeemWinner := by
  intro v t
  cases t
  simp [plan, winningBalance, redeemable, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    release_ok, and_assoc]
  intro _ _
  constructor
  · rintro ⟨_, h, rfl, rfl, rfl, rfl⟩
    exact ⟨h, rfl, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl, rfl⟩
    exact ⟨_, h, rfl, rfl, rfl, rfl⟩

theorem claimConservation : ClaimConservation := by
  intro op v t ok
  by_cases split : op = 3
  · subst op
    obtain ⟨_, _, backing, pay, _⟩ := (splitPair v t).mp ok
    exact ⟨.inl rfl, by rw [ite_eq_left rfl, pay, backing]⟩
  by_cases merge : op = 4
  · subst op
    obtain ⟨_, _, _, _, backing, pay, _⟩ := (mergePair v t).mp ok
    exact ⟨.inr (.inl rfl), by rw [ite_eq_right split, pay, backing]⟩
  have redeem : op = 5 := by
    by_cases other : op = 5
    · exact other
    simp [plan, split, merge, other, Scalar.eval_ok_bind, Scalar.eval_ok_require] at ok
  subst op
  exact ⟨.inr (.inr rfl), by rw [ite_eq_right split]; exact ((redeemWinner v t).mp ok).2.2.1⟩

theorem claimBacking : ClaimBacking := by
  intro op v t isPass supply ok live backed
  have ⟨opcodes, backing⟩ := claimConservation op v t ok
  have same : (if isPass then t.pass else t.fail) = t.pay := by
    rcases opcodes with rfl | rfl | rfl
    · obtain ⟨_, _, _, pay, p, f⟩ := (splitPair v t).mp ok
      simp [p, f, pay]
    · obtain ⟨_, _, _, _, _, pay, p, f⟩ := (mergePair v t).mp ok
      simp [p, f, pay]
    · obtain ⟨outcome, _, _, pay, p, f⟩ := (redeemWinner v t).mp ok
      rw [p, f, pay]
      rcases live with early | decided
      · simp [early] at outcome
      · cases isPass <;> simp [decided]
  dsimp only
  rw [same]
  by_cases split : op = 3
  · rw [ite_eq_left split] at backing ⊢
    intro _
    omega
  · rw [ite_eq_right split] at backing ⊢
    intro burned
    have := burned split
    omega

end Percolator.Futarchy.Proofs
