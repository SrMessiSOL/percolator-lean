import Percolator.Futarchy.Audit.GenesisFunding
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Funding

private theorem legSelection {n l : Nat} (book ballot pool receipt : Fin n)
    (a : Inputs (Fin n)) (b matchKey : Bool)
    (h : (branch b (readLeg (l := l) book ballot pool receipt true)
      (readLeg book ballot pool receipt false)).eval a = .ok matchKey) :
    let s := Book.readBytes (a.acct book).data
    let x := Ballot.readBytes (a.acct ballot).data
    (if b then s.buffer else s.insurance) = a.key pool ∧
    (matchKey → (if b then x.bufferReceipt else x.insuranceReceipt) = a.key receipt) := by
  have route : (readLeg (l := l) book ballot pool receipt b).eval a = .ok matchKey := by
    cases b <;> exact h
  cases b <;> simp only [readLeg, Bool.false_eq_true, ↓reduceIte] at route <;>
    svm_query_ok [Book.q.buffer, Book.q.insurance, Ballot.q.bufferReceipt, Ballot.q.insuranceReceipt] at route
  all_goals
    dsimp (config := { instances := true }) only [Query.Key.get] at route
    obtain ⟨key, rfl⟩ := route
    exact ⟨of_decide_eq_true key, of_decide_eq_true⟩

theorem genesisPosition : GenesisPosition := by
  intro n l book ballot owner pool receipt program a v
  dsimp only
  intro h
  svm_query_ok [position, Ballot.q.book, Ballot.q.owner, Book.q.insProgram, Book.q.phase,
    Book.q.voteEnd, Book.q.triggerEnd, Book.q.principal, Ballot.q.principal, Ballot.q.weight,
    Ballot.q.buffer, Ballot.q.insurance] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨b, o, p, _, k, leg, rfl⟩ := h
  obtain ⟨bound, linked⟩ := legSelection book ballot pool receipt a _ k leg
  exact ⟨of_decide_eq_true b, of_decide_eq_true o, of_decide_eq_true p,
    bound, linked, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem keyBranch (b : Bool) (x y : Pubkey) :
    chooseKey b x y = if b then x else y := by
  cases b <;> rfl

theorem genesisDeposit : GenesisDeposit := by
  intro sig slot v t
  dsimp only
  intro h
  simp only [depositHandler, increase, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    decide_eq_true_eq, beq_iff_eq, compatible, Bool.or_eq_true] at h
  obtain ⟨_, phase, _, start, _, stop, _, votes, _, amount, _, bound, x, hx, y, hy, z, hz, rfl⟩ := h
  refine ⟨phase, start, stop, votes, amount, bound, (checkedAdd_exact hx).2.2,
    (checkedAdd_exact hy).2.2, (checkedAdd_exact hz).2.2, rfl, rfl, rfl, ?_⟩
  simp only [depositHandler, keyBranch, chooseAmount]
  rfl

private theorem eligibility (v : Position) (slot : UInt64)
    (h : (eligible v slot).eval = .ok ()) :
    v.linked ∧ 0 < v.nominal ∧ 0 < v.shares ∧
      (slot < v.voteEnd → v.votes = 0) ∧
      (v.voteEnd ≤ slot → v.phase ≠ 0 ∨ v.trigger ≤ slot) := by
  simp only [eligible, owned, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq] at h
  obtain ⟨_, ⟨_, link, _, nominal, shares⟩, exit⟩ := h
  refine ⟨link, nominal, shares, ?_, ?_⟩
  · intro lt
    simpa only [mayExit, lt, ↓reduceIte, beq_iff_eq] using exit
  · intro le
    have late : ¬slot < v.voteEnd := by omega
    simpa only [mayExit, late, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] using exit

theorem genesisQueue : GenesisQueue := by
  intro sig slot v p
  dsimp only
  intro h
  obtain ⟨link, nominal, shares, noVote, settled⟩ := eligibility v slot h
  exact ⟨link, nominal, shares, noVote, settled, rfl, rfl⟩

theorem genesisDebit : GenesisDebit := by
  intro sig f slot v t
  dsimp only
  intro either
  have h : (decrease v.pos slot).eval = .ok t := either.elim id id
  simp only [decrease, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨⟨⟩, he, x, hx, y, hy, rfl⟩ := h
  obtain ⟨link, nominal, shares, noVote, settled⟩ := eligibility v.pos slot he
  obtain ⟨xle, _, total⟩ := checkedSub_exact hx
  obtain ⟨yle, _, principal⟩ := checkedSub_exact hy
  refine ⟨link, nominal, shares, noVote, settled, ?_, ?_,
    principal ▸ Nat.sub_add_cancel yle, rfl, rfl, fun _ => rfl⟩
  · intro early
    simp only [chooseAmount, decide_eq_true_eq, early, ↓reduceIte] at total xle
    exact total ▸ Nat.sub_add_cancel xle
  · intro le
    have late : ¬slot < v.pos.voteEnd := by omega
    apply UInt64.toNat_inj.mp
    simpa only [chooseAmount, decide_eq_true_eq, late, ↓reduceIte, UInt64.reduceToNat,
      Nat.sub_zero] using total

theorem genesisInsuranceIn : GenesisInsuranceIn := by
  intro sig slot v t p
  exact ⟨.tail _ (.tail _ (.head _)), rfl⟩

theorem genesisInsuranceOut : GenesisInsuranceOut := by
  intro sig slot v t p
  exact ⟨.tail _ (.tail _ (.head _)), rfl⟩

theorem genesisFundingBounds : GenesisFundingBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro sig slot <;> constructor
  · dsl_bounded depositHandler sig slot
  · dsl_safe depositHandler sig slot
  · dsl_bounded withdrawHandler sig slot
  · dsl_safe withdrawHandler sig slot
  · dsl_bounded requestHandler sig slot
  · dsl_safe requestHandler sig slot
  · dsl_bounded forfeitHandler sig slot
  · dsl_safe forfeitHandler sig slot
  · dsl_bounded Funding.cancelHandler sig slot
  · dsl_safe Funding.cancelHandler sig slot

end Percolator.Futarchy.Proofs
