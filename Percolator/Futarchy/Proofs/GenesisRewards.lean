import Percolator.Futarchy.Audit.GenesisRewards
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Rewards
open Percolator.Incentives (ReceiptCheckpoint IncentiveTarget)

theorem genesisRewardOwner : GenesisRewardOwner := by
  intro n l book ballot owner cfg target receipt inc a
  dsimp only
  intro h
  svm_query_ok [linked, Ballot.q.book, Ballot.q.owner, Book.q.incProgram, Book.q.distributor,
    IncentiveTarget.q.cfg, IncentiveTarget.q.receiptProgram, Book.q.insProgram,
    Ballot.q.insuranceReceipt, Ballot.q.bufferReceipt, IncentiveTarget.q.targetKey,
    Book.q.insurance, Book.q.buffer] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨bookOk, voter, program, distributor, parent, insurance, leg⟩ := h
  refine ⟨of_decide_eq_true bookOk, of_decide_eq_true voter, of_decide_eq_true program,
    of_decide_eq_true distributor, of_decide_eq_true parent, of_decide_eq_true insurance, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at leg
  rcases leg with ⟨key, pool⟩ | ⟨key, pool⟩
  · exact .inl ⟨of_decide_eq_true key, of_decide_eq_true pool⟩
  · exact .inr ⟨of_decide_eq_true key, of_decide_eq_true pool⟩

theorem genesisRewardCheckpoint : GenesisRewardCheckpoint := by
  intro n l cfg ballot target receipt checkpoint a
  dsimp only
  intro h
  svm_query_ok [recorded, ReceiptCheckpoint.q.cfg, ReceiptCheckpoint.q.owner,
    ReceiptCheckpoint.q.target, ReceiptCheckpoint.q.receiptKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨parent, voter, pool, receiptOk⟩ := h
  exact ⟨of_decide_eq_true parent, of_decide_eq_true voter,
    of_decide_eq_true pool, of_decide_eq_true receiptOk⟩

theorem genesisRewardDestination : GenesisRewardDestination := by
  intro sig slot a
  dsimp only
  intro h
  svm_query_ok [Rewards.claimHandler, Book.q.mint, Book.q.mintAuthority] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, route, snapshot, coin, auth, _, mint, dest⟩ := h
  exact ⟨route, snapshot, of_decide_eq_true coin, of_decide_eq_true auth,
    of_decide_eq_true mint, of_decide_eq_true dest⟩

theorem genesisRewardOpenCall : GenesisRewardOpenCall := fun _ _ _ => ⟨.head _, rfl⟩

theorem genesisRewardSubmitCall : GenesisRewardSubmitCall := fun _ _ _ _ => ⟨.head _, rfl⟩

theorem genesisRewardClaimCall : GenesisRewardClaimCall := fun _ _ _ => ⟨.head _, rfl⟩

theorem genesisRewardBounds : GenesisRewardBounds := by
  refine ⟨?_, ?_, ?_⟩ <;> intro sig slot <;> constructor
  · dsl_bounded openHandler sig slot
  · dsl_safe openHandler sig slot
  · dsl_bounded submitHandler sig slot
  · dsl_safe submitHandler sig slot
  · dsl_bounded Rewards.claimHandler sig slot
  · dsl_safe Rewards.claimHandler sig slot

end Percolator.Futarchy.Proofs
