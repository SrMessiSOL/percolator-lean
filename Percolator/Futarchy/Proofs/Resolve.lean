import Percolator.Futarchy.Audit.Resolve
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator.Futarchy.Audit
open Percolator.Incentives

theorem marketBinding : MarketBinding := by
  intro slot x v
  dsimp only
  dsl_unpack settleHandler
  simp [lamports, GovProposal.q.passed, GovProposal.q.pad, GovProposal.q.actionKind,
      GovProposal.q.targetKind, GovProposal.q.realm, GovProposal.q.proposalId,
      GovProposal.q.votingEndSlot, Decision.q.outcome, Decision.q.proposal, Decision.q.realm,
      Decision.q.proposalId, Decision.q.endSlot, Decision.q.coveredThrough, Decision.q.liquidityGap,
      Decision.q.passHigh, Decision.q.passLow, Decision.q.failHigh, Decision.q.failLow,
      Query.word, Query.byte]
  intro _ _ _
  rfl

theorem vetoBinding : VetoBinding := by
  intro slot x v
  dsimp only
  dsl_unpack cancelHandler
  simp [lamports, GovProposal.q.passed, GovProposal.q.pad, GovProposal.q.actionKind,
      GovProposal.q.targetKind, GovProposal.q.newValue, GovProposal.q.realm,
      GovProposal.q.targetKey, GovProposal.q.proposalId, Query.word, Query.byte]
  intro _ _ _
  rfl

theorem marketDecides : MarketDecides := by
  intro v slot won
  dsimp only
  have price : wins v.passHigh v.passLow v.failHigh v.failLow v.gap = true ↔
      v.gap = 0 ∧ 0 < v.failHigh.toNat * 2^64 + v.failLow.toNat ∧
      v.failHigh.toNat * 2^64 + v.failLow.toNat < v.passHigh.toNat * 2^64 + v.passLow.toNat := by
    simp only [wins, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, ne_eq, ← UInt64.toNat_inj,
      UInt64.reduceToNat, and_assoc, Nat.reducePow]
    have loFail := UInt64.toNat_lt v.failLow
    have loPass := UInt64.toNat_lt v.passLow
    apply and_congr_right
    intro _
    apply and_congr <;> omega
  cases won <;> simp [settleHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, Bool.eq_false_iff, price]

theorem decisionWrites : DecisionWrites := by
  intro v slot won
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem vetoWrites : VetoWrites := by
  intro v slot
  exact ⟨rfl, rfl⟩

theorem accountBounds : AccountBounds := by
  intro slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded settleHandler slot
  · dsl_safe settleHandler slot
  · dsl_bounded cancelHandler slot
  · dsl_safe cancelHandler slot

end Percolator.Futarchy.Proofs
