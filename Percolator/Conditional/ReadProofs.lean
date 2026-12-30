import Percolator.Conditional.Program
import Percolator.Proofs.ChecksInsideReward
import LeanSVM.Verify.DslAuto

/-! The source-level read contract of lean-svm for the deployed table.
    This contract covers guarded queries, not address gates, after-hooks,
    external program execution or compiler-generated memory accesses. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Reads
open LeanSVM LeanSVM.Verify

private theorem unrolled {raw expected : Ptr → SolanaM Unit} (e : raw = expected)
    (h : ChecksInside expected) : ChecksInside raw := e.symm ▸ h

private theorem collectRow : ChecksInside collect := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Funding.collectHandler s t

private theorem openRealmRow : ChecksInside openRealm := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Percolator.GovernanceModule.OpenRealm.handler s t

private theorem proposeRow : ChecksInside propose := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Percolator.GovernanceModule.proposeHandler t

private theorem configureRow : ChecksInside configure := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Funding.Configure.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  dsl_bounded Funding.configureHandler t

private theorem openDecisionRow : ChecksInside openDecision := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Opening.decisionHandler t

private theorem openPositionRow : ChecksInside openPosition := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Custody.Open.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  dsl_bounded Custody.openHandler t

private theorem depositQuoteRow : ChecksInside depositQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Custody.Move.putQuote s t

private theorem depositCoinRow : ChecksInside depositCoin := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Custody.Move.putCoin s t

private theorem withdrawQuoteRow : ChecksInside withdrawQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Custody.Move.takeQuote s t

private theorem withdrawCoinRow : ChecksInside withdrawCoin := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Custody.Move.takeCoin s t

private theorem openBooksRow : ChecksInside openBooks := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Batches.openHandler t

private theorem placeOrderRow : ChecksInside placeOrder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Orders.placeHandler t

private theorem sealBookRow : ChecksInside sealBook := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Batches.sealHandler t

private theorem combineBooksRow : ChecksInside combineBooks := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Batches.combineHandler t

private theorem finishDecisionRow : ChecksInside finishDecision := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Close.handler s t

private theorem postOrderRow : ChecksInside postOrder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Orders.postHandler t

private theorem openVetoRow : ChecksInside openVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Challenge.start t

private theorem finishVetoRow : ChecksInside finishVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  dsl_bounded Challenge.finish s t

private theorem releaseVetoRow : ChecksInside releaseVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Challenge.unusedHold t

private theorem openAdditionRow : ChecksInside openAddition := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Opening.additionHandler t

private theorem releaseRemainderRow : ChecksInside releaseRemainder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Challenge.childHold t

theorem allRows : ∀ r ∈ rows, ChecksInside r.2 := by
  intro r member
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Percolator.ChecksInside.Reward.initRewardRow
  · exact Percolator.ChecksInside.Reward.startEpochRow
  · exact Percolator.ChecksInside.Reward.submitBidRow
  · exact Percolator.ChecksInside.Reward.settleEpochRow
  · exact Percolator.ChecksInside.Reward.claimQuoteRow
  · exact collectRow
  · exact openRealmRow
  · exact proposeRow
  · exact configureRow
  · exact openDecisionRow
  · exact openPositionRow
  · exact depositQuoteRow
  · exact depositCoinRow
  · exact withdrawQuoteRow
  · exact withdrawCoinRow
  · exact openBooksRow
  · exact placeOrderRow
  · exact sealBookRow
  · exact combineBooksRow
  · exact finishDecisionRow
  · exact postOrderRow
  · exact openVetoRow
  · exact finishVetoRow
  · exact releaseVetoRow
  · exact openAdditionRow
  · exact releaseRemainderRow

theorem conditionalChecksInside : ChecksInside dispatch := by
  have router : dispatch = CheckedDispatch.dispatchRows rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [router]
  exact .table _ _ allRows

#print axioms conditionalChecksInside

end Percolator.Conditional.Reads
