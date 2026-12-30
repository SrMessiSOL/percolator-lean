import Percolator.Futarchy.Audit.DispatchBounds
import LeanSVM.Verify.DslAuto
import Percolator.Futarchy.Proofs.Resolve
import Percolator.Futarchy.Proofs.ClaimBounds
import Percolator.Futarchy.Proofs.SpotBounds
import Percolator.Futarchy.Proofs.LP
import Percolator.Futarchy.Proofs.LiveTokens
import Percolator.Futarchy.Proofs.Clock

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify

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

private theorem bindPoolRow : ChecksInside Seed.bindPool := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.signed _ _ _ _ fun s t => (spotBindBounds s t).1)

private theorem initAuctionRow : ChecksInside Seed.initAuction := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Seed.setupHandler s t

private theorem startAuctionRow : ChecksInside Seed.startAuction := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Seed.roundHandler s t

private theorem bidRow : ChecksInside Seed.bid := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Seed.bidHandler t

private theorem settleAuctionRow : ChecksInside Seed.settleAuction := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Seed.awardHandler s t

private theorem payoutRow : ChecksInside Seed.payout := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Seed.payoutHandler t

private theorem activateRow : ChecksInside Seed.activate := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Seed.activateHandler s t

private theorem abandonRow : ChecksInside Seed.abandon := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Seed.Shortfall.handler s t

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

private theorem startRow : ChecksInside Timed.start := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  exact .exactly _ _ (.handler _ _ fun t => (clockBounds t).2.2.2.2.1)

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

-- The exhaustive split is over the production rows, so adding another
-- opcode also requires a proof for the new row.
theorem allRows : ∀ r ∈ Timed.rows, ChecksInside r.2 := by
  intro r member
  simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact settleRow
  · exact cancelRow
  · exact createRow
  · exact splitRow
  · exact mergeRow
  · exact redeemRow
  · exact bindPoolRow
  · exact sellRow
  · exact buyRow
  · exact collectBaseRow
  · exact collectQuoteRow
  · exact startRow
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
  · exact initAuctionRow
  · exact startAuctionRow
  · exact bidRow
  · exact settleAuctionRow
  · exact payoutRow
  · exact activateRow
  · exact abandonRow

end DispatchBounds

theorem timedChecksInside : Audit.TimedChecksInside := by
  have router : Timed.dispatch = CheckedDispatch.dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  unfold Audit.TimedChecksInside
  rw [router]
  exact .table _ _ DispatchBounds.allRows

end Percolator.Futarchy.Proofs
