import Percolator.Conditional.Audit.BooksOpen
import Percolator.Conditional.Proofs.BooksPin
import Percolator.Conditional.Proofs.Post
import Percolator.Conditional.ReserveProofs

/-! # Reserve quote and open the original session in one instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksOpen
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open Percolator.Conditional.Opening Percolator.Conditional.Audit.BooksOpen

private theorem wholeLots (atoms lot lots : UInt64) :
    (Scalar.add (atoms / lot) (if atoms / lot * lot == atoms then 0 else 1)).eval = .ok lots ↔
      lots.toNat = atoms.toNat / lot.toNat + (if atoms.toNat % lot.toNat = 0 then 0 else 1) := by
  have fits : atoms.toNat / lot.toNat * lot.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) atoms.toNat_lt
  have whole : atoms / lot * lot = atoms ↔ atoms.toNat % lot.toNat = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt fits,
      Nat.mul_comm (atoms.toNat / lot.toNat)]
    have := Nat.div_add_mod atoms.toNat lot.toNat
    omega
  simp only [Books.sum_ok, UInt64.toNat_div, beq_iff_eq, whole]
  split <;> rfl

/-- The atom calculation agrees with the same rounding law as posting fees.
    Its checked sum must fit even when the final lot count would be small. -/
theorem virtual_iff (pot rate lot lots : UInt64) :
    (virtualLots pot rate lot).eval = .ok lots ↔ VirtualBid pot rate lot lots := by
  have atoms_iff (atoms : UInt64) :
      (∃ q, (Scalar.mulDiv pot rate 1000000).eval = .ok q ∧
        (Scalar.add q (extraAtom pot rate q)).eval = .ok atoms) ↔
      atoms.toNat = (pot.toNat * rate.toNat + 999999) / 1000000 := by
    have fee := Post.charge_iff pot rate atoms
    simp only [Orders.charge, Scalar.eval_ok_bind] at fee
    exact fee
  simp only [virtualLots, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    exists_unit, decide_eq_true_eq, wholeLots]
  constructor
  · rintro ⟨pos, q, floor, atoms, sum, rounded⟩
    exact ⟨pos, atoms, (atoms_iff atoms).mp ⟨q, floor, sum⟩, rounded⟩
  · rintro ⟨pos, atoms, paid, rounded⟩
    obtain ⟨q, floor, sum⟩ := (atoms_iff atoms).mpr paid
    exact ⟨pos, q, floor, atoms, sum, rounded⟩

theorem plan_iff (v : View) (slot : UInt64) (r : Plan) :
    (Opening.plan v slot).eval = .ok r ↔ Funded v slot r := by
  simp only [Opening.plan, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    exists_unit, beq_iff_eq, decide_eq_true_eq, Books.sum_ok, Books.product_ok, Books.sub_ok, virtual_iff]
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
  rcases listed with rfl | rfl | rfl | rfl <;> decide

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
  rcases listed with rfl | rfl | rfl | rfl <;> decide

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
