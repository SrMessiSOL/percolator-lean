import Percolator.Futarchy.Proofs.GovernanceHistory
import Percolator.Incentives.Proofs.TargetOnce

/-!
# The proposal interface required by Incentives

Read live proposal accounts exactly as Incentives does. For histories that
project to the checked proposal transitions, derive the original
GovernanceKeeps contract. No coin-voting history is used.

The projection premise is explicit. Proving it for all transactions of
Genesis.dispatch remains a distinct refinement obligation.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Futarchy.ProposalHistory

noncomputable def project (gov : Pubkey) (c : Chain) : Ledger := by
  classical
  exact {
    next := fun k => if Percolator.Governance.Audit.IsRealm c gov k then
      (Percolator.Governance.Audit.realmAt c k).nextProposalId else 0
    row := fun k => if IsGovProposal c gov k then some (govProposalAt c k) else none }

theorem startsBlank (gov : Pubkey) (c : Chain) (fresh : StartsNew gov c) :
    project gov c = blank := by
  have noRealm : ∀ k, ¬ Percolator.Governance.Audit.IsRealm c gov k :=
    fun k h => fresh.unowned k h.2.1
  have noProposal : ∀ k, ¬ IsGovProposal c gov k := fun k h => fresh.unowned k h.2.1
  simp [project, blank, noRealm, noProposal]

private theorem present {c : Chain} {gov k : Pubkey} (h : IsGovProposal c gov k) :
    (project gov c).row k = some (govProposalAt c k) := by
  simp [project, h]

private theorem sameProposal {a b : GovProposal} (h : Follows a b) : SameProposal a b := by
  have votes := congrArg GovProposal.yesVotes h.same
  change b.yesVotes = a.yesVotes at votes
  refine ⟨h.same.trans ?_, ?_, h.passed⟩
  · rw [votes]
  · rw [votes]
    exact UInt64.le_refl _

/-- Apply the two history promises directly to the original interface. -/
theorem keeps {gov : Pubkey} {c d : Chain}
    (start : Path blank (project gov c)) (steps : Path (project gov c) (project gov d)) :
    GovernanceKeeps gov c d := by
  constructor
  · intro k j a b realm number
    obtain ⟨eq, follows⟩ := Proofs.oneProposalPerNumber _ _ k j _ _ start steps
      (present a) (present b) realm number
    exact ⟨eq, sameProposal follows⟩
  · intro k a passed _
    obtain ⟨b, atB, follows, _⟩ := Proofs.whatPassedStays _ _ k _ steps (present a) passed
    by_cases live : IsGovProposal d gov k
    · have eq := Option.some.inj (atB.symm.trans (present live))
      subst b
      exact ⟨live, sameProposal follows⟩
    · simp [project, live] at atB

end Percolator.Futarchy.GovernanceBridge
