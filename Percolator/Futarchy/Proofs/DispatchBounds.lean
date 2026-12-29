import Percolator.Futarchy.Audit.DispatchBounds
import LeanSVM.Verify.DslAuto
import Percolator.Futarchy.Proofs.Resolve
import Percolator.Futarchy.Proofs.ClaimBounds
import Percolator.Futarchy.Proofs.SpotBounds
import Percolator.Futarchy.Proofs.LP
import Percolator.Futarchy.Proofs.LiveTokens
import Percolator.Futarchy.Proofs.Clock
import Percolator.Futarchy.Proofs.GenesisOpen
import Percolator.Futarchy.Proofs.GenesisVote
import Percolator.Futarchy.Proofs.GenesisMarkets
import Percolator.Futarchy.Proofs.GenesisFunding
import Percolator.Futarchy.Proofs.GenesisEmissions
import Percolator.Futarchy.Proofs.GenesisRewards
import Percolator.Futarchy.Proofs.GenesisPayout
import Percolator.Futarchy.Proofs.Admission
import Percolator.Futarchy.Proofs.Execution

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify Percolator.Futarchy.Genesis

namespace DispatchBounds

-- The unroller carries a proof that its output equals the declared entry.
-- Recover that very entry, including its account-count check and PDA gate.
private theorem unrolled {raw expected : Ptr → SolanaM Unit} (e : raw = expected)
    (h : ChecksInside expected) : ChecksInside raw := e.symm ▸ h

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem settleRow : ChecksInside settle := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (accountBounds t).1)

private theorem cancelRow : ChecksInside cancel := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (accountBounds t).2.2.1)

private theorem createRow : ChecksInside Claims.create := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (claimInitBounds s t).1)

private theorem splitRow : ChecksInside Claims.split := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (claimSplitBounds s t).1)

private theorem mergeRow : ChecksInside Claims.merge := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (claimMergeBounds s t).1)

private theorem redeemRow : ChecksInside Claims.redeem := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (claimRedeemBounds s t).1)

private theorem installRow : ChecksInside install := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisMarketBounds s t).1)

private theorem sellRow : ChecksInside Spot.sell := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (spotSwapBounds false s t).1)

private theorem buyRow : ChecksInside Spot.buy := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (spotSwapBounds true s t).1)

private theorem collectBaseRow : ChecksInside Spot.collectBase := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (spotSweepBounds false s t).1)

private theorem collectQuoteRow : ChecksInside Spot.collectQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (spotSweepBounds true s t).1)

private theorem activateRow : ChecksInside activate := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded gatedHandler t

private theorem releaseRow : ChecksInside LP.release := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (lpBounds t).2.2.1)

private theorem redeemBaseRow : ChecksInside LP.redeemBase := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (lpRedemptionBounds false s t).1)

private theorem redeemQuoteRow : ChecksInside LP.redeemQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (lpRedemptionBounds true s t).1)

private theorem exchangeRow : ChecksInside Live.exchange := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (liveSwapBounds s t).1)

private theorem configureRow : ChecksInside Timed.configure := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (clockBounds t).1)

private theorem issueRow : ChecksInside Timed.issue := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Timed.Issue.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  exact .exactly _ _ (.create _ _ _ fun t => (clockBounds t).2.2.1)

private theorem observeRow : ChecksInside Timed.observe := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (clockBounds t).2.2.2.2.2.2.1)

private theorem sealDecisionRow : ChecksInside Timed.sealDecision := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (clockBounds t).2.2.2.2.2.2.2.2.1)

private theorem openRealmRow : ChecksInside Timed.openRealm := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Percolator.GovernanceModule.OpenRealm.handler s t

private theorem proposeRow : ChecksInside Timed.propose := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Percolator.GovernanceModule.proposeHandler t

private theorem emptyClaimRow : ChecksInside Live.emptyClaim := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Live.Swap.emptyHandler t

private theorem beginGenesisRow : ChecksInside beginGenesis := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisOpenBounds s t).1)

private theorem submitPlanRow : ChecksInside submitPlan := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (genesisVoteBounds true t).1)

private theorem allocateRow : ChecksInside allocate := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (genesisVoteBounds true t).2.2.1)

private theorem registerBallotRow : ChecksInside registerBallot := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Register.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  dsl_bounded Register.handler t

private theorem fundRow : ChecksInside fund := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisFundingBounds.1 s t).1)

private theorem backRow : ChecksInside back := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (genesisVoteBounds true t).2.2.2.2.1)

private theorem retractRow : ChecksInside retract := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (genesisVoteBounds false t).2.2.2.2.1)

private theorem electRow : ChecksInside elect := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (genesisVoteBounds true t).2.2.2.2.2.2.1)

private theorem claimCoinRow : ChecksInside claimCoin := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded claimHandler s t

private theorem expireRow : ChecksInside expire := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded expireHandler s t

private theorem lockRow : ChecksInside lock := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (admissionBounds s t).1)

private theorem unlockRow : ChecksInside unlock := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (admissionBounds s t).2.2.1)

private theorem requestRow : ChecksInside request := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisFundingBounds.2.2.1 s t).1)

private theorem withdrawRow : ChecksInside withdraw := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisFundingBounds.2.1 s t).1)

private theorem forfeitRow : ChecksInside forfeit := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisFundingBounds.2.2.2.1 s t).1)

private theorem cancelExitRow : ChecksInside cancelExit := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisFundingBounds.2.2.2.2 s t).1)

private theorem startEmissionsRow : ChecksInside startEmissions := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisEmissionBounds s t).1)

private theorem checkpointRow : ChecksInside checkpoint := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisRewardBounds.1 s t).1)

private theorem submitScoreRow : ChecksInside submitScore := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisRewardBounds.2.1 s t).1)

private theorem collectRewardRow : ChecksInside collectReward := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (genesisRewardBounds.2.2 s t).1)

private theorem applyRateRow : ChecksInside applyRate := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.1 t).1)

private theorem applyWeightRow : ChecksInside applyWeight := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.2.1 t).1)

private theorem addTargetRow : ChecksInside addTarget := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.2.2.1 t).1)

private theorem revokeRateRow : ChecksInside revokeRate := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.2.2.2.1 t).1)

private theorem revokeWeightRow : ChecksInside revokeWeight := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.2.2.2.2.1 t).1)

private theorem revokeTargetRow : ChecksInside revokeTarget := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (executionBounds.2.2.2.2.2 t).1)

-- The exhaustive split is over the production rows, so adding another
-- opcode also requires a proof for the new row.
theorem allRows : ∀ r ∈ Genesis.rows, ChecksInside r.2 := by
  intro r member
  simp only [Genesis.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact settleRow
  · exact cancelRow
  · exact createRow
  · exact splitRow
  · exact mergeRow
  · exact redeemRow
  · exact installRow
  · exact sellRow
  · exact buyRow
  · exact collectBaseRow
  · exact collectQuoteRow
  · exact activateRow
  · exact releaseRow
  · exact redeemBaseRow
  · exact redeemQuoteRow
  · exact exchangeRow
  · exact configureRow
  · exact issueRow
  · exact observeRow
  · exact sealDecisionRow
  · exact openRealmRow
  · exact proposeRow
  · exact emptyClaimRow
  · exact beginGenesisRow
  · exact submitPlanRow
  · exact allocateRow
  · exact registerBallotRow
  · exact fundRow
  · exact backRow
  · exact retractRow
  · exact electRow
  · exact claimCoinRow
  · exact expireRow
  · exact lockRow
  · exact unlockRow
  · exact requestRow
  · exact withdrawRow
  · exact forfeitRow
  · exact cancelExitRow
  · exact startEmissionsRow
  · exact checkpointRow
  · exact submitScoreRow
  · exact collectRewardRow
  · exact applyRateRow
  · exact applyWeightRow
  · exact addTargetRow
  · exact revokeRateRow
  · exact revokeWeightRow
  · exact revokeTargetRow

end DispatchBounds

theorem genesisChecksInside : Audit.GenesisChecksInside := by
  have router : Genesis.dispatch = CheckedDispatch.dispatchRows Genesis.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  unfold Audit.GenesisChecksInside
  rw [router]
  exact .table _ _ DispatchBounds.allRows

end Percolator.Futarchy.Proofs
