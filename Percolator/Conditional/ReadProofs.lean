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
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt

private theorem unrolled {raw expected : Ptr → SolanaM Unit} (e : raw = expected)
    (h : ChecksInside expected) : ChecksInside raw := e.symm ▸ h

theorem collectBounded (s : PdaSigner (Fin 10)) (t : UInt64) :
    (Funding.collectHandler s t).toUpdateN.Bounded := by
  dsl_bounded Funding.collectHandler s t

private theorem collectRow : ChecksInside collect := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact collectBounded s t

theorem openRealmBounded (s : PdaSigner (Fin Percolator.GovernanceModule.OpenRealm.count)) (t : UInt64) :
    (Percolator.GovernanceModule.OpenRealm.handler s t).toUpdateN.Bounded := by
  dsl_bounded Percolator.GovernanceModule.OpenRealm.handler s t

private theorem openRealmRow : ChecksInside openRealm := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact openRealmBounded s t

theorem proposeBounded (t : UInt64) :
    (Percolator.GovernanceModule.proposeHandler t).toUpdateN.Bounded := by
  dsl_bounded Percolator.GovernanceModule.proposeHandler t

private theorem proposeRow : ChecksInside propose := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact proposeBounded t

theorem configureBounded (t : UInt64) :
    (Funding.configureHandler t).toUpdateN.Bounded := by
  dsl_bounded Funding.configureHandler t

private theorem configureRow : ChecksInside configure := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Funding.Configure.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  exact configureBounded t

open LeanSVM.Verify.Query in
theorem openDecisionBounded (t : UInt64) :
    (Opening.decisionHandler t).toUpdateN.Bounded := by
  refine (Opening.decisionHandler t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    dsimp only [Opening.decisionHandler, Opening.decisionBase, Opening.handler]
    dsl_unfold_queries
    svm_query_bounds [Opening.decisionHandler]
    all_goals first
      | exact True.intro
      | dsl_in_spec sat
      | dsl_checked
      | (dsl_split_guards <;> (simp_all <;> decide))

private theorem openDecisionRow : ChecksInside openDecision := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact openDecisionBounded t

theorem openPositionBounded (t : UInt64) :
    (Custody.openHandler t).toUpdateN.Bounded := by
  dsl_bounded Custody.openHandler t

private theorem openPositionRow : ChecksInside openPosition := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Custody.Open.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  exact openPositionBounded t

theorem depositQuoteBounded (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    (Custody.Move.putQuote s t).toUpdateN.Bounded := by
  dsl_bounded Custody.Move.putQuote s t

private theorem depositQuoteRow : ChecksInside depositQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact depositQuoteBounded s t

theorem depositCoinBounded (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    (Custody.Move.putCoin s t).toUpdateN.Bounded := by
  dsl_bounded Custody.Move.putCoin s t

private theorem depositCoinRow : ChecksInside depositCoin := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact depositCoinBounded s t

theorem withdrawQuoteBounded (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    (Custody.Move.takeQuote s t).toUpdateN.Bounded := by
  dsl_bounded Custody.Move.takeQuote s t

private theorem withdrawQuoteRow : ChecksInside withdrawQuote := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact withdrawQuoteBounded s t

theorem withdrawCoinBounded (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    (Custody.Move.takeCoin s t).toUpdateN.Bounded := by
  dsl_bounded Custody.Move.takeCoin s t

private theorem withdrawCoinRow : ChecksInside withdrawCoin := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact withdrawCoinBounded s t

theorem openBooksBounded (t : UInt64) :
    (Batches.openHandler t).toUpdateN.Bounded := by
  dsl_bounded Batches.openHandler t

private theorem openBooksRow : ChecksInside openBooks := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact openBooksBounded t

theorem placeOrderBounded (t : UInt64) :
    (Orders.placeHandler t).toUpdateN.Bounded := by
  dsl_bounded Orders.placeHandler t

private theorem placeOrderRow : ChecksInside placeOrder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact placeOrderBounded t

theorem sealBookBounded (t : UInt64) :
    (Batches.sealHandler t).toUpdateN.Bounded := by
  dsl_bounded Batches.sealHandler t

private theorem sealBookRow : ChecksInside sealBook := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact sealBookBounded t

theorem combineBooksBounded (t : UInt64) :
    (Batches.combineHandler t).toUpdateN.Bounded := by
  dsl_bounded Batches.combineHandler t

private theorem combineBooksRow : ChecksInside combineBooks := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact combineBooksBounded t

theorem finishDecisionBounded (s : PdaSigner (Fin Close.Finish.count)) (t : UInt64) :
    (Close.handler s t).toUpdateN.Bounded := by
  dsl_bounded Close.handler s t

private theorem finishDecisionRow : ChecksInside finishDecision := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact finishDecisionBounded s t

theorem postOrderBounded (t : UInt64) :
    (Orders.postHandler t).toUpdateN.Bounded := by
  dsl_bounded Orders.postHandler t

private theorem postOrderRow : ChecksInside postOrder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact postOrderBounded t

open LeanSVM.Verify.Query

/- Isolate the two optional records before proving the caller's guards.
   Neither account has a positive minimum size in the handler specs. -/
private theorem applied {n : Nat} (x : Inputs (Fin n)) (terms original target inc mark : Fin n)
    (ht : Fits x terms 0 Terms.size.toNat) (ho : Fits x original 0 Session.size.toNat) :
    (VetoClock.wasApplied terms original target inc mark).bounded x := by
  unfold VetoClock.wasApplied
  dsl_unfold_queries
  svm_query_bounds [VetoClock.wasApplied]
  all_goals first
    | exact True.intro | (refine Nat.le_trans ?_ ht; decide)
    | (refine Nat.le_trans ?_ ho; decide)

private theorem pending {n : Nat} (x : Inputs (Fin n)) (terms original target inc watch : Fin n)
    (ht : Fits x terms 0 Terms.size.toNat) (ho : Fits x original 0 Session.size.toNat)
    (hp : Fits x target 0 Percolator.Incentives.GovProposal.size.toNat)
    (kind : UInt8) (number flag : UInt64) :
    (VetoClock.targetPlan terms original target inc watch kind number flag).bounded x := by
  unfold VetoClock.targetPlan
  dsl_unfold_queries
  svm_query_bounds [VetoClock.targetPlan]
  all_goals first
    | exact True.intro | (refine Nat.le_trans ?_ ht; decide)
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
  all_goals first
    | exact True.intro | exact a | apply p
    | (refine Nat.le_trans ?_ ht; decide) | (refine Nat.le_trans ?_ ho; decide)
    | (refine Nat.le_trans ?_ hp; decide)

theorem openVetoBounded (t : UInt64) :
    (Challenge.start t).toUpdateN.Bounded := by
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

private theorem openVetoRow : ChecksInside openVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact openVetoBounded t

theorem finishVetoBounded (s : PdaSigner (Fin Challenge.Finish.count)) (t : UInt64) :
    (Challenge.finish s t).toUpdateN.Bounded := by
  refine (Challenge.finish s t).bounded ?wf (fun x _ sat _ => ?read)
  case wf => dsl_each decide
  case read =>
    have clock := timing x Challenge.Finish.terms Challenge.Finish.original Challenge.Finish.target Challenge.Finish.inc Challenge.Finish.watch Challenge.Finish.mark
      (by dsl_in_spec sat) (by dsl_in_spec sat) (by dsl_in_spec sat)
    have market : (Close.readMarket Challenge.Finish.decision Challenge.Finish.terms Challenge.Finish.config Challenge.Finish.proposal Challenge.Finish.escrow Challenge.Finish.mint Challenge.Finish.token).bounded x := by
      unfold Close.readMarket
      dsl_unfold_queries
      svm_query_bounds [Close.readMarket]
      all_goals first | dsl_in_spec sat | exact True.intro
    dsimp only [Challenge.finish]
    generalize Close.readMarket Challenge.Finish.decision Challenge.Finish.terms Challenge.Finish.config Challenge.Finish.proposal Challenge.Finish.escrow Challenge.Finish.mint Challenge.Finish.token = m at market ⊢
    generalize VetoClock.timing Challenge.Finish.terms Challenge.Finish.original Challenge.Finish.target Challenge.Finish.inc Challenge.Finish.watch Challenge.Finish.mark = q at clock ⊢
    dsl_unfold_queries
    svm_query_bounds [Challenge.finish]
    all_goals first | exact market | exact clock | dsl_in_spec sat | exact True.intro

private theorem finishVetoRow : ChecksInside finishVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.signed _ _ _ _ fun s t => ?_)
  exact finishVetoBounded s t

theorem releaseVetoBounded (t : UInt64) :
    (Challenge.unusedHold t).toUpdateN.Bounded := by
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

private theorem releaseVetoRow : ChecksInside releaseVeto := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact releaseVetoBounded t

theorem openAdditionBounded (t : UInt64) :
    (Opening.additionHandler t).toUpdateN.Bounded := by
  dsl_bounded Opening.additionHandler t

private theorem openAdditionRow : ChecksInside openAddition := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact openAdditionBounded t

theorem releaseRemainderBounded (t : UInt64) :
    (Challenge.childHold t).toUpdateN.Bounded := by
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

private theorem releaseRemainderRow : ChecksInside releaseRemainder := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact releaseRemainderBounded t

theorem prepareBookBounded (t : UInt64) :
    (Preparation.bookHandler t).toUpdateN.Bounded := by
  dsl_bounded Preparation.bookHandler t

private theorem prepareBookRow : ChecksInside prepareBook := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Preparation.Prepare.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  exact prepareBookBounded t

theorem prepareTicketBounded (t : UInt64) :
    (Preparation.ticketHandler t).toUpdateN.Bounded := by
  dsl_bounded Preparation.ticketHandler t

private theorem prepareTicketRow : ChecksInside prepareTicket := by
  refine unrolled (congrArg (fun run => CheckedDispatch.exactly Preparation.Prepare.count run Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) ?_
  refine .exactly _ _ (.create _ _ _ fun t => ?_)
  exact prepareTicketBounded t

theorem cancelPreparationBounded (t : UInt64) :
    (Preparation.cancelBase t).toUpdateN.Bounded := by
  dsl_bounded Preparation.cancelBase t

private theorem cancelPreparationRow : ChecksInside cancelPreparation := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact cancelPreparationBounded t

theorem closeTicketBounded (t : UInt64) :
    (Cleanup.closeTicketBase t).toUpdateN.Bounded := by
  dsl_bounded Cleanup.closeTicketBase t

private theorem closeTicketRow : ChecksInside closeTicket := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact closeTicketBounded t

theorem closeBookBounded (t : UInt64) :
    (Cleanup.closeBookBase t).toUpdateN.Bounded := by
  dsl_bounded Cleanup.closeBookBase t

private theorem closeBookRow : ChecksInside closeBook := by
  refine unrolled (funext fun _ => DslEvent.verifiedBody_eq ..) ?_
  refine .exactly _ _ (.handler _ _ fun t => ?_)
  exact closeBookBounded t

theorem allRows : ∀ r ∈ rows, ChecksInside r.2 := by
  intro r member
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prepareBookRow
  · exact prepareTicketRow
  · exact cancelPreparationRow
  · exact closeTicketRow
  · exact closeBookRow

theorem conditionalChecksInside : ChecksInside dispatch := by
  have router : dispatch = CheckedDispatch.dispatchRows rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [router]
  exact .table _ _ allRows

#print axioms conditionalChecksInside

end Percolator.Conditional.Reads
