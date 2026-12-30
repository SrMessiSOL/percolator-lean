import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs

/-!
# Placing and posting orders through the conditional program

The source-level dispatch proofs use the guarded reads, the checked
computations and the writes of the handlers themselves. The two operations
update local records without invoking another program.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.OrderSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

theorem placeSafe (t : UInt64) : (Orders.placeHandler t).toUpdateN.Safe := by
  dsl_safe Orders.placeHandler t

theorem postSafe (t : UInt64) : (Orders.postHandler t).toUpdateN.Safe := by
  dsl_safe Orders.postHandler t

theorem placeRow : ((16 : UInt8), exactly Orders.Place.count
    (Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : placeOrder = exactly Orders.Place.count
      (Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem postRow : ((20 : UInt8), exactly Orders.Post.count
    (Handler.entry Orders.postHandler getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : postOrder = exactly Orders.Post.count
      (Handler.entry Orders.postHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

/-- Even without assuming enough accounts to index the handler, success
    requires exactly its six declared accounts. -/
theorem placeExactly : Attempt.Exactly dispatch 16 Orders.Place.count :=
  Attempt.exactlyOf (inner := Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument)
    (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes placeRow) ok

theorem postExactly : Attempt.Exactly dispatch 20 Orders.Post.count :=
  Attempt.exactlyOf (inner := Handler.entry Orders.postHandler getClockSlot Err.invalidArgument)
    (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes postRow) ok

/-- Meets includes the account count, distinct keys, account specifications,
    and successful reads and reservation. The read checks the exact length. -/
theorem place_iff (d : Attempt dispatch 16 Orders.Place.count) :
    d.ok ↔ 25 ≤ d.ix.size ∧ d.Meets (Orders.placeHandler d.c.slot) := by
  refine d.quiet_iff Orders.placeHandler Program.dispatch_eq placeRow (placeSafe _)
    (Reads.placeOrderBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p listed
  simp only [Orders.placeHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide

theorem post_iff (d : Attempt dispatch 20 Orders.Post.count) :
    d.ok ↔ 1 ≤ d.ix.size ∧ d.Meets (Orders.postHandler d.c.slot) := by
  refine d.quiet_iff Orders.postHandler Program.dispatch_eq postRow (postSafe _)
    (Reads.postOrderBounded _) (fun _ _ _ _ => rfl) ?_ (by decide) Program.unique
  intro p listed
  simp only [Orders.postHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> decide

/-- The book, position and new ticket get precisely the declared writes.
    The successful reservation is obtained from the call itself. -/
theorem placeWrote (d : Attempt dispatch 16 Orders.Place.count) (ok : d.ok) :
    d.calls = [] ∧ ∃ (v : Orders.Submission) (r : Orders.Reservation),
      Orders.submission.eval d.inputs = .ok v ∧ (Orders.reserve v d.c.slot).eval = .ok r ∧
      WroteBut d.c d.committed d.pid (List.ofFn fun i =>
        (d.key ((Orders.placeHandler d.c.slot).targets i),
          ((Orders.placeHandler d.c.slot).fields i v d.c.slot r).words)) [] := by
  obtain ⟨_, _, _, v, r, read, plan⟩ := ((place_iff d).mp ok).2
  obtain ⟨_, calls, wrote⟩ := d.quiet_did Orders.placeHandler Program.dispatch_eq placeRow
    (placeSafe _) (Reads.placeOrderBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  exact ⟨calls, v, r, read, plan, wrote v r read plan⟩

/-- Posting changes only the position, ticket and Reward configuration.
    The settlement result is computed from the committed book and ticket. -/
theorem postWrote (d : Attempt dispatch 20 Orders.Post.count) (ok : d.ok) :
    d.calls = [] ∧ ∃ (v : Orders.Sealed) (r : Orders.Posted),
      Orders.sealedRead.eval d.inputs = .ok v ∧ (Orders.settle v d.c.slot).eval = .ok r ∧
      WroteBut d.c d.committed d.pid (List.ofFn fun i =>
        (d.key ((Orders.postHandler d.c.slot).targets i),
          ((Orders.postHandler d.c.slot).fields i v d.c.slot r).words)) [] := by
  obtain ⟨_, _, _, v, r, read, plan⟩ := ((post_iff d).mp ok).2
  obtain ⟨_, calls, wrote⟩ := d.quiet_did Orders.postHandler Program.dispatch_eq postRow
    (postSafe _) (Reads.postOrderBounded _) (fun _ _ _ _ => rfl) ok (by decide) Program.unique
  exact ⟨calls, v, r, read, plan, wrote v r read plan⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.OrderSafety."

end Percolator.Conditional.Proofs.OrderSafety
