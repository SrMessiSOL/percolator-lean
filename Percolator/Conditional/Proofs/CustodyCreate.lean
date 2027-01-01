import Percolator.Conditional.Audit.Custody
import Percolator.Conditional.Proofs.Records
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs
import LeanSVM.Verify.HandlerMeetsCreate

/-! A successful creation makes the canonical empty position for the two keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyCreate
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open Percolator.Conditional.Custody Percolator.Conditional.Audit.Custody

theorem row : ((10 : UInt8), exactly Open.count
    (Handler.createEntry createPosition openHandler Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : openPosition = exactly Open.count
      (Handler.createEntry createPosition openHandler Err.invalidArgument) Err.invalidArgument :=
    congrArg (fun run => exactly Open.count run Err.invalidArgument) (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [← eq]
  simp [rows]

theorem safe (slot : UInt64) : (openHandler slot).toUpdateN.Safe := by
  exact (openHandler slot).toVerifiedHandlerN.safe (tSpecs := nofun)
    nofun nofun nofun nofun (fun _ _ _ _ _ _ _ _ _ => nofun)

private theorem seen (d : Create) (v : Opening) (read : (openHandler d.c.slot).read.eval d.inputs = .ok v) :
    d.ix.size = 1 ∧ d.decision.before.outcome = 0 ∧
    v = ⟨d.decision.key, d.user.key, d.decision.before.endSlot⟩ := by
  rw [← d.ix_size_iff 1 (by decide)]
  query_ok [openHandler, DslPubkeyQuery.readKey, Session.eval_q.outcome, Session.eval_q.endSlot] at read
  exact ⟨read.1, read.2.1, read.2.2.symm⟩

theorem payerEmpty (d : Create) (ok : d.ok) :
    0 < missing d.c.rent d.position Position.size → d.payer.old.data.size = 0 := by
  obtain ⟨met, issued⟩ := d.met_create_routed openHandler (Program.routes row) (safe _)
    (Reads.openPositionBounded _) nofun ok
  obtain ⟨v, r, read, computed⟩ := met.reads
  have it := issued _ _ read computed
  exact fun h => it.created.payerEmpty (Nat.lt_of_sub_pos h)

theorem created : CreatedPosition := by
  have route := Program.routes row
  refine ⟨Attempt.exactlyOf (inner := Handler.createEntry createPosition openHandler Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed route ok), ?_⟩
  intro d ok
  obtain ⟨⟨_, different, specs, v, r, read, computed⟩, made⟩ :=
    d.met_create_routed openHandler route (safe _) (Reads.openPositionBounded _) nofun ok
  have madeIt := made _ _ read computed
  have signed : d.key Open.user ∈ d.sg := of_decide_eq_true
    ((specs _ (.tail _ (.tail _ (.tail _ (.head _))))).signer rfl)
  obtain ⟨len, active, rfl⟩ := seen d v read
  cases r
  simp only [openHandler, Scalar.eval_ok_require, decide_eq_true_eq] at computed
  have canonical := (d.address_iff createPosition.owned).mp madeIt.address
  have seeds : createPosition.address.flatBytes d.inputs =
      u32ToLeBytes 0x534F5042 ++ pubkeyToBytes d.decision.key ++ pubkeyToBytes d.user.key := List.append_nil _
  rw [seeds] at canonical
  obtain ⟨fresh, paid, _, bytes⟩ := d.created ok madeIt.created id Position.readBytes
  refine ⟨different, len, signed, madeIt.signed, active, computed, canonical, fresh, paid, ?_, madeIt.calls, ?_⟩
  · exact (congrArg Position.readBytes bytes).trans
      (Position.readBytes_init _ (blank d.decision.key d.user.key) (by decide))
  · have wrote : WroteBut d.c d.committed d.pid [] [d.payer.key, d.position.key] := madeIt.wrote
    exact d.onlyChanges wrote (fun _ no => nomatch no) (fun _ mem => mem)

end Percolator.Conditional.Proofs.CustodyCreate
