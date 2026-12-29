import Percolator.Futarchy.Audit.GenesisVote
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

theorem genesisPlanBinding : GenesisPlanBinding := by
  intro slot a v h
  svm_query_ok [planHandler, Book.q.phase, Book.q.dao, Book.q.start, Book.q.voteEnd,
    DslPubkeyQuery.readKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, _, realm, rfl⟩ := h
  exact ⟨len, rfl, rfl, rfl, rfl, rfl, .tail _ (.tail _ (.tail _ (.head _))),
    of_decide_eq_true realm, rfl, rfl, rfl⟩

theorem genesisVetoWindow : GenesisVetoWindow := by
  intro v slot h
  simp only [planHandler, policy, Scalar.eval_ok_bind] at h
  obtain ⟨_, window, _⟩ := h
  simp only [vetoWindow, Scalar.eval_ok_bind, Scalar.eval_ok_require, decide_eq_true_eq] at window
  obtain ⟨_, epoch, _, period, _, sub, _, voting, _, room, _, add, _, application, _⟩ := window
  obtain ⟨delay, _, full⟩ := checkedSub_exact sub
  obtain ⟨span, _, epochs⟩ := checkedAdd_exact add
  have slots := (mulDivFloor_exact voting).2.2.1
  have fits := (mulDivFloor_exact application).2.1
  simp only [full, epochs, UInt64.reduceToNat, Nat.div_one] at slots fits
  refine ⟨UInt64.le_iff_toNat_le.mp epoch, delay, UInt64.lt_iff_toNat_lt.mp period,
    ?_, span, fits⟩
  exact (UInt64.le_iff_toNat_le.mp room).trans_eq slots

theorem genesisVetoMargin : GenesisVetoMargin := by
  intro v slot elapsed ok current
  obtain ⟨_, delay, _, room, _⟩ := genesisVetoWindow v slot ok
  have splitDelay : v.delay.toNat * v.epoch.toNat =
      (v.delay.toNat - 2) * v.epoch.toNat + 2 * v.epoch.toNat := by
    rw [← Nat.add_mul, Nat.sub_add_cancel delay]
  omega

theorem genesisPlan : GenesisPlan := fun _ _ => ⟨rfl, rfl⟩

theorem genesisSigners : GenesisSigners := fun _ _ =>
  ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩

theorem genesisAppendBinding : GenesisAppendBinding := by
  intro slot a v
  dsimp only
  intro h
  svm_query_ok [appendHandler, Book.q.phase, Plan.q.book, Plan.q.author, argByteAt,
    Book.q.lpVault, Book.q.supply, Plan.q.allocated, Plan.q.entries, Plan.q.lpCoin,
    Book.q.voteEnd, DslPubkeyQuery.readKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, phase, book, author, lp, rfl⟩ := h
  refine ⟨phase, of_decide_eq_true book, of_decide_eq_true author, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  have eq := congrArg (fun b => b = true) lp
  simp only [beq_iff_eq] at eq
  exact ⟨fun h => of_decide_eq_true (Eq.mp eq h), fun h => Eq.mpr eq (decide_eq_true h)⟩

theorem genesisAppend : GenesisAppend := by
  intro slot v total h
  by_cases lp : v.lp = 1 <;>
    simp only [appendHandler, extendPlan, Scalar.eval_ok_bind, Scalar.eval_ok_require,
      Scalar.eval_ok_pure, decide_eq_true_eq, beq_iff_eq, lp, ↓reduceIte] at h
  · obtain ⟨_, before, _, _, _, pos, _, _, _, fresh, _, plus, _, le, rfl⟩ := h
    have eq := (checkedAdd_exact plus).2.2
    have step := UInt64.lt_iff_toNat_lt.mp pos
    have cap := UInt64.le_iff_toNat_le.mp le
    exact ⟨before, pos, UInt64.lt_iff_toNat_lt.mpr (by omega), eq, le, fun _ => fresh⟩
  · obtain ⟨_, before, _, _, _, pos, _, _, _, plus, _, le, rfl⟩ := h
    have eq := (checkedAdd_exact plus).2.2
    have step := UInt64.lt_iff_toNat_lt.mp pos
    have cap := UInt64.le_iff_toNat_le.mp le
    exact ⟨before, pos, UInt64.lt_iff_toNat_lt.mpr (by omega), eq, le, fun h => (lp h).elim⟩

theorem genesisEntry : GenesisEntry := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem genesisVoteBinding : GenesisVoteBinding := by
  intro back slot a v
  dsimp only
  intro h
  svm_query_ok [voteHandler, Book.q.phase, Plan.q.book, Ballot.q.book, Ballot.q.owner,
    Plan.q.allocated, Book.q.supply, Plan.q.lpCoin, Ballot.q.weight, Ballot.q.choice,
    Ballot.q.principal, Book.q.voted, Plan.q.support, Book.q.voteEnd, DslPubkeyQuery.readKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, phase, plan, book, owner, full, lp, choice, rfl⟩ := h
  refine ⟨phase, of_decide_eq_true plan, of_decide_eq_true book, of_decide_eq_true owner,
    full, lp, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pos
  simp only [Bool.or_eq_true, beq_iff_eq] at choice
  exact of_decide_eq_true (choice.resolve_left pos)

theorem genesisVoteConservation : GenesisVoteConservation := by
  intro back slot v t h
  cases back <;>
    simp only [voteHandler, tally, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
      Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte] at h <;>
    obtain ⟨_, guard, _, hv, _, hs, _, av, _, asup, rfl⟩ := h <;>
    obtain ⟨lv, _, ev⟩ := checkedSub_exact hv <;>
    obtain ⟨ls, _, es⟩ := checkedSub_exact hs <;>
    have x := (checkedAdd_exact av).2.2 <;>
    have y := (checkedAdd_exact asup).2.2 <;>
    refine ⟨guard.1, guard.2, rfl, ?_, ?_⟩ <;>
    dsimp only <;> omega

theorem genesisFrozen : GenesisFrozen := by
  intro back slot v t ended ok
  have before := (genesisVoteConservation back slot v t ok).1
  exact (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp ended)) (UInt64.lt_iff_toNat_lt.mp before)

theorem genesisRefresh : GenesisRefresh := by
  intro slot v t same h
  obtain ⟨_, _, eq, voted, support⟩ := genesisVoteConservation true slot v t h
  have old : t.weight = v.old := eq.trans same.symm
  rw [old] at voted support
  exact ⟨UInt64.toNat_inj.mp (Nat.add_right_cancel voted),
    UInt64.toNat_inj.mp (Nat.add_right_cancel support), old⟩

theorem genesisVoteWrites : GenesisVoteWrites := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem genesisSealBinding : GenesisSealBinding := by
  intro slot a v
  dsimp only
  intro h
  svm_query_ok [sealHandler, Book.q.phase, Plan.q.book, Book.q.principal, Book.q.voted,
    Plan.q.support, Book.q.supply, Plan.q.allocated, Plan.q.lpCoin, Book.q.voteEnd,
    Book.q.triggerEnd, Book.q.claimSlots, Book.q.bump, DslPubkeyQuery.readKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, phase, book, rfl⟩ := h
  exact ⟨phase, of_decide_eq_true book, rfl⟩

private theorem strictMajority (n v : UInt64) : n / 2 < v ↔ n.toNat < 2 * v.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div]
  change n.toNat / 2 < v.toNat ↔ _
  omega

theorem genesisMajorities : GenesisMajorities := by
  intro v slot
  simp [sealHandler, qualify, Scalar.eval_ok_bind, Scalar.eval_ok_require, strictMajority, and_assoc]

private theorem accumulated {supply total : UInt64} {rows : List UInt64}
    (h : GenesisRows supply total rows) : (rows.map UInt64.toNat).sum = total.toNat := by
  induction h with
  | empty => rfl
  | @append slot total v rows _ _ ok ih =>
    have plus := (genesisAppend slot v total ok).2.2.2.1
    rw [List.map_cons, List.sum_cons, ih, plus, Nat.add_comm]

theorem genesisAllocation : GenesisAllocation := by
  intro v slot rows h ok
  rw [accumulated h, ((genesisMajorities v slot).mp ok).2.2.1]

theorem genesisDeadline : GenesisDeadline := by
  intro v slot
  refine ⟨rfl, rfl, ?_⟩
  simp only [deadlineAt, apply_ite UInt64.toNat, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_add, UInt64.reduceToNat]
  have hs : slot.toNat < 2^64 := slot.toNat_lt
  have hd : v.duration.toNat < 2^64 := v.duration.toNat_lt
  by_cases fits : slot.toNat + v.duration.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt fits]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fits), Nat.mod_eq_of_lt (by omega)]
    split <;> omega

theorem genesisVoteBounds : GenesisVoteBounds := by
  intro back slot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsl_bounded planHandler slot
  · dsl_safe planHandler slot
  · dsl_bounded appendHandler slot
  · dsl_safe appendHandler slot
  · dsl_bounded voteHandler back slot
  · dsl_safe voteHandler back slot
  · dsl_bounded sealHandler slot
  · dsl_safe sealHandler slot

end Percolator.Futarchy.Proofs
