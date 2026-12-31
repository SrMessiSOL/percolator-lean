import Percolator.Conditional.Audit.BooksOpen
import Percolator.Conditional.Proofs.BooksPin
import Percolator.Conditional.Proofs.Books
import Percolator.Conditional.ReserveProofs

/-! # Reserve quote and open the original session in one instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksOpen
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open Percolator.Conditional.Opening Percolator.Conditional.Audit.BooksOpen

theorem plan_iff (v : View) (slot : UInt64) (r : Plan) :
    (Opening.plan v slot).eval = .ok r ↔ Funded v slot r := by
  simp only [Opening.plan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    exists_unit, beq_iff_eq, Books.sum_ok, Books.product_ok, Books.sub_ok]
  exact Iff.rfl

/-! ### Op 9 -/

private theorem decisionSafe (slot : UInt64) : (decisionHandler slot).toUpdateN.Safe := by
  dsl_safe decisionHandler slot

private theorem decisionRow : ((9 : UInt8), exactly Decision.count
    (Handler.entry decisionHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : openDecision = exactly Decision.count
      (Handler.entry decisionHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem decisionGuard (d : Change) :
    BooksPin.Guarded d decisionHandler appliedAddress Decision.terms := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · change ∀ i, vec3 Decision.decision Decision.config Decision.proposal i ≠ Decision.terms
    decide
  · intro sat
    have size : UInt64.ofNat (d.inputs.acct Decision.terms).data.size = Terms.size :=
      (sat _ (.tail _ (.head _))).exactSize Terms.size rfl
    refine ⟨?_, ?_, trivial, trivial⟩
    · change Query.Fits d.inputs Decision.terms Terms.incProgramOff 32
      unfold Query.Fits
      rw [size]
      decide
    · change Query.Fits d.inputs Decision.terms Terms.incentivesOff 32
      unfold Query.Fits
      rw [size]
      decide
  · intro y keys same
    unfold PdaCheck.matchesPda PdaSeeds.canonical
    simp only [appliedAddress, PdaSeeds.flatBytes, PdaSeedItem.account, PdaSeedItem.bytes, Query.Key.get, keys, same]

theorem decisionOnlyIf : Change.OnlyIf := by
  refine ⟨Attempt.exactlyOf (inner := Handler.entry decisionHandler getClockSlot Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed (Program.routes decisionRow) ok), ?_⟩
  intro d ok
  obtain ⟨⟨count, distinct, specs, v, r, read, plan⟩, pin, _⟩ :=
    BooksPin.did d decisionHandler appliedAddress (decisionGuard d) (Program.routes decisionRow)
      (decisionSafe _) (Reads.openDecisionBounded _) ok
  exact ⟨pin, v, r, ⟨count, distinct, specs, read⟩, (plan_iff v d.c.slot r).mp plan⟩

theorem decisionWorks : Change.Works := by
  rintro d ⟨pin, v, r, ⟨count, distinct, specs, read⟩, funded⟩
  refine BooksPin.works d decisionHandler appliedAddress (decisionGuard d) (Program.routes decisionRow)
    (decisionSafe _) (Reads.openDecisionBounded _) ?_
    ⟨count, distinct, specs, v, r, read, (plan_iff v d.c.slot r).mpr funded⟩ pin
  intro p listed
  simp only [decisionHandler, decisionBase, Opening.handler,
    List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide

theorem decisionEffect : Change.Effect := by
  intro d ok
  obtain ⟨⟨count, distinct, specs, v, r, read, plan⟩, _, silent, written⟩ :=
    BooksPin.did d decisionHandler appliedAddress (decisionGuard d) (Program.routes decisionRow)
      (decisionSafe _) (Reads.openDecisionBounded _) ok
  exact ⟨silent, v, r, ⟨count, distinct, specs, read⟩, (plan_iff v d.c.slot r).mp plan,
    ReserveProofs.opened (v := v) (r := r) (slot := d.c.slot) plan, written v r read plan⟩

/-! ### Op 24 -/

private theorem additionSafe (slot : UInt64) : (additionHandler slot).toUpdateN.Safe := by
  dsl_safe additionHandler slot

private theorem additionRow : ((24 : UInt8), exactly Addition.count
    (Handler.entry additionHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : openAddition = exactly Addition.count
      (Handler.entry additionHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem additionGuard (d : AddTarget) :
    BooksPin.Guarded d additionHandler address Addition.terms := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · change ∀ i, vec3 Addition.decision Addition.config Addition.proposal i ≠ Addition.terms
    decide
  · exact fun _ => ⟨trivial, trivial, trivial, trivial⟩
  · intro y keys _
    unfold PdaCheck.matchesPda PdaSeeds.canonical
    simp only [address, PdaSeeds.flatBytes, PdaSeedItem.account, PdaSeedItem.bytes, Query.Key.get, keys]

theorem additionOnlyIf : AddTarget.OnlyIf := by
  refine ⟨Attempt.exactlyOf (inner := Handler.entry additionHandler getClockSlot Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed (Program.routes additionRow) ok), ?_⟩
  intro d ok
  obtain ⟨⟨count, distinct, specs, v, r, read, plan⟩, pin, _⟩ :=
    BooksPin.did d additionHandler address (additionGuard d) (Program.routes additionRow)
      (additionSafe _) (Reads.openAdditionBounded _) ok
  exact ⟨pin, v, r, ⟨count, distinct, specs, read⟩, (plan_iff v d.c.slot r).mp plan⟩

theorem additionWorks : AddTarget.Works := by
  rintro d ⟨pin, v, r, ⟨count, distinct, specs, read⟩, funded⟩
  refine BooksPin.works d additionHandler address (additionGuard d) (Program.routes additionRow)
    (additionSafe _) (Reads.openAdditionBounded _) ?_
    ⟨count, distinct, specs, v, r, read, (plan_iff v d.c.slot r).mpr funded⟩ pin
  intro p listed
  simp only [additionHandler, additionBase, Opening.handler,
    List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide

theorem additionEffect : AddTarget.Effect := by
  intro d ok
  obtain ⟨⟨count, distinct, specs, v, r, read, plan⟩, _, silent, written⟩ :=
    BooksPin.did d additionHandler address (additionGuard d) (Program.routes additionRow)
      (additionSafe _) (Reads.openAdditionBounded _) ok
  exact ⟨silent, v, r, ⟨count, distinct, specs, read⟩, (plan_iff v d.c.slot r).mp plan,
    ReserveProofs.opened (v := v) (r := r) (slot := d.c.slot) plan, written v r read plan⟩

theorem promises : Promises :=
  ⟨⟨decisionOnlyIf, decisionWorks, decisionEffect⟩, additionOnlyIf, additionWorks, additionEffect⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksOpen."

end Percolator.Conditional.Proofs.BooksOpen
