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

open LeanSVM.Verify.Query

/- Isolate the two optional records before proving the caller's guards.
   Neither account has a positive minimum size in the handler specs. -/
private theorem applied {n : Nat} (x : Inputs (Fin n)) (terms original target inc mark : Fin n)
    (ht : Fits x terms 0 Terms.size.toNat) (ho : Fits x original 0 Session.size.toNat) :
    (VetoClock.wasApplied terms original target inc mark).bounded x := by
  unfold VetoClock.wasApplied
  dsl_unfold_queries
  svm_query_bounds [VetoClock.wasApplied]
  all_goals first | exact True.intro | (refine Nat.le_trans ?_ ht; decide)
    | (refine Nat.le_trans ?_ ho; decide)

private theorem pending {n : Nat} (x : Inputs (Fin n)) (terms original target inc watch : Fin n)
    (ht : Fits x terms 0 Terms.size.toNat) (ho : Fits x original 0 Session.size.toNat)
    (hp : Fits x target 0 Percolator.Incentives.GovProposal.size.toNat)
    (kind : UInt8) (number flag : UInt64) :
    (VetoClock.targetPlan terms original target inc watch kind number flag).bounded x := by
  unfold VetoClock.targetPlan
  dsl_unfold_queries
  svm_query_bounds [VetoClock.targetPlan]
  all_goals first | exact True.intro | (refine Nat.le_trans ?_ ht; decide)
    | (refine Nat.le_trans ?_ ho; decide) | (refine Nat.le_trans ?_ hp; decide)

private theorem timing {n : Nat} (x : Inputs (Fin n)) (terms original target inc watch mark : Fin n)
    (ht : Fits x terms 0 Terms.size.toNat) (ho : Fits x original 0 Session.size.toNat)
    (hp : Fits x target 0 Percolator.Incentives.GovProposal.size.toNat) :
    (VetoClock.timing terms original target inc watch mark).bounded x := by
  have a := applied x terms original target inc mark ht ho
  have p := pending x terms original target inc watch ht ho hp
  unfold VetoClock.timing
  generalize VetoClock.wasApplied terms original target inc mark = qa at a ⊢
  generalize VetoClock.targetPlan terms original target inc watch = qp at p ⊢
  dsl_unfold_queries
  svm_query_bounds [Query.mulDiv, Query.add]
  all_goals first | exact True.intro | exact a | apply p
    | (refine Nat.le_trans ?_ ht; decide) | (refine Nat.le_trans ?_ ho; decide)
    | (refine Nat.le_trans ?_ hp; decide)

private theorem openVetoRow : ChecksInside openVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  refine (Challenge.start t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    have clock := timing x Challenge.Start.terms Challenge.Start.original Challenge.Start.target Challenge.Start.inc Challenge.Start.watch Challenge.Start.mark
      (by dsl_in_spec sat) (by dsl_in_spec sat) (by dsl_in_spec sat)
    dsimp only [Challenge.start]
    generalize VetoClock.timing Challenge.Start.terms Challenge.Start.original Challenge.Start.target Challenge.Start.inc Challenge.Start.watch Challenge.Start.mark = q at clock ⊢
    dsl_unfold_queries
    svm_query_bounds [Challenge.start]
    all_goals first | exact clock | dsl_in_spec sat | exact True.intro

private theorem finishVetoRow : ChecksInside finishVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  refine (Challenge.finish s t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    have clock := timing x Challenge.Finish.terms Challenge.Finish.original Challenge.Finish.target Challenge.Finish.inc Challenge.Finish.watch Challenge.Finish.mark
      (by dsl_in_spec sat) (by dsl_in_spec sat) (by dsl_in_spec sat)
    dsimp only [Challenge.finish]
    generalize VetoClock.timing Challenge.Finish.terms Challenge.Finish.original Challenge.Finish.target Challenge.Finish.inc Challenge.Finish.watch Challenge.Finish.mark = q at clock ⊢
    dsl_unfold_queries
    svm_query_bounds [Challenge.finish]
    all_goals first | exact clock | dsl_in_spec sat | exact True.intro

private theorem releaseVetoRow : ChecksInside releaseVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  refine (Challenge.unusedHold t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    have clock := timing x Challenge.Unused.terms Challenge.Unused.decision Challenge.Unused.target Challenge.Unused.inc Challenge.Unused.watch Challenge.Unused.mark
      (by dsl_in_spec sat) (by dsl_in_spec sat) (by dsl_in_spec sat)
    dsimp only [Challenge.unusedHold, Challenge.release]
    generalize VetoClock.timing Challenge.Unused.terms Challenge.Unused.decision Challenge.Unused.target Challenge.Unused.inc Challenge.Unused.watch Challenge.Unused.mark = q at clock ⊢
    dsl_unfold_queries
    svm_query_bounds [Challenge.unusedHold]
    all_goals first | exact clock | dsl_in_spec sat | exact True.intro

private theorem openAdditionRow : ChecksInside openAddition := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  dsl_bounded Opening.additionHandler t

private theorem releaseRemainderRow : ChecksInside releaseRemainder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  refine (Challenge.childHold t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    have clock := timing x Challenge.Remainder.terms Challenge.Remainder.original Challenge.Remainder.target Challenge.Remainder.inc Challenge.Remainder.watch Challenge.Remainder.mark
      (by dsl_in_spec sat) (by dsl_in_spec sat) (by dsl_in_spec sat)
    dsimp only [Challenge.childHold, Challenge.release]
    generalize VetoClock.timing Challenge.Remainder.terms Challenge.Remainder.original Challenge.Remainder.target Challenge.Remainder.inc Challenge.Remainder.watch Challenge.Remainder.mark = q at clock ⊢
    dsl_unfold_queries
    svm_query_bounds [Challenge.childHold]
    all_goals first | exact clock | dsl_in_spec sat | exact True.intro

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
