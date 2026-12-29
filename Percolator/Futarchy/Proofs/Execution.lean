import Percolator.Futarchy.Audit.Execution
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Execution
open Percolator.Incentives (GovProposal IncentiveConfig)

theorem executionApproved : ExecutionApproved := by
  intro n book decision proposal cfg inc kind a id
  dsimp only
  intro h
  svm_query_ok [approved, Book.q.phase, Book.q.distributor, Book.q.incProgram, Book.q.dao,
    Book.q.mint, Book.q.pool, IncentiveConfig.q.govProgram, IncentiveConfig.q.govRealm,
    IncentiveConfig.q.mint, GovProposal.q.realm, GovProposal.q.proposalId, GovProposal.q.votingEndSlot,
    GovProposal.q.passed, GovProposal.q.pad, GovProposal.q.actionKind, Decision.q.realm,
    Decision.q.pool, Decision.q.proposal, Decision.q.proposalId, Decision.q.endSlot,
    Decision.q.coveredThrough, Decision.q.liquidityGap, Decision.q.outcome] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, phase, dist, prog, owner, realm, mint, pr, dr, pool, key, num, pos, deadline,
    cover, gap, won, passed, pad, action, rfl⟩ := h
  exact ⟨len, phase, of_decide_eq_true dist, of_decide_eq_true prog, of_decide_eq_true owner,
    of_decide_eq_true realm, of_decide_eq_true mint, of_decide_eq_true pr, of_decide_eq_true dr,
    of_decide_eq_true pool, of_decide_eq_true key, num, pos, deadline, cover, gap, won,
    passed, pad, action, rfl⟩

theorem executionRevoked : ExecutionRevoked := by
  intro n veto original kind a
  dsimp only
  intro h
  svm_query_ok [revoked, GovProposal.q.realm, GovProposal.q.targetKey, GovProposal.q.newValue,
    GovProposal.q.proposalId, GovProposal.q.passed, GovProposal.q.pad, GovProposal.q.actionKind] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨realm, key, num, state, pad, action⟩ := h
  exact ⟨of_decide_eq_true realm, of_decide_eq_true key, num, state, pad, action⟩

theorem executionRate : ExecutionRate := fun _ _ _ => ⟨rfl, rfl⟩
theorem executionWeight : ExecutionWeight := fun _ _ _ => ⟨rfl, rfl⟩
theorem executionNewTarget : ExecutionNewTarget := fun _ _ _ => ⟨rfl, rfl⟩
theorem executionUndoRate : ExecutionUndoRate := fun _ _ _ => ⟨rfl, rfl⟩
theorem executionUndoWeight : ExecutionUndoWeight := fun _ _ _ => ⟨rfl, rfl⟩
theorem executionUndoAdd : ExecutionUndoAdd := fun _ _ _ => ⟨rfl, rfl⟩

theorem executionBounds : ExecutionBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro slot <;> constructor
  · dsl_bounded applyRate slot
  · dsl_safe applyRate slot
  · dsl_bounded applyWeight slot
  · dsl_safe applyWeight slot
  · dsl_bounded addTarget slot
  · dsl_safe addTarget slot
  · dsl_bounded revokeRate slot
  · dsl_safe revokeRate slot
  · dsl_bounded revokeWeight slot
  · dsl_safe revokeWeight slot
  · dsl_bounded revokeTarget slot
  · dsl_safe revokeTarget slot

end Percolator.Futarchy.Proofs
