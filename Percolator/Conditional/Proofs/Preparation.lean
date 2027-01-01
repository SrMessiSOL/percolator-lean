import Percolator.Conditional.Audit.Preparation
import Percolator.Conditional.Proofs.Prepared
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs

/-! The address, funds and header come from the creation call. Cancellation
    is a separate close operation restricted to the temporary marker. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.Preparation
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query LeanSVM.Verify.DslMultiWrite
open Percolator.Conditional.Preparation Percolator.Conditional.Audit.Preparation

private def opcode (receipt : Bool) : UInt8 := if receipt then 27 else 26
private def allocate (receipt : Bool) := if receipt then createTicket else createBook
private def build (receipt : Bool) := prepare (opcode receipt).toUInt64
private def tag (receipt : Bool) : UInt32 := if receipt then 0x54525042 else 0x42525042
private def bytes (receipt : Bool) := if receipt then Ticket.size else Book.size

private theorem row (receipt : Bool) : (opcode receipt, exactly Prepare.count
    (Handler.createEntry (allocate receipt) (build receipt) Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  cases receipt
  · have eq : prepareBook = exactly Prepare.count
        (Handler.createEntry (allocate false) (build false) Err.invalidArgument) Err.invalidArgument :=
      congrArg (fun run => exactly Prepare.count run Err.invalidArgument) (funext fun _ => DslEvent.verifiedBody_eq ..)
    rw [← eq]
    simp [rows, opcode]
  · have eq : prepareTicket = exactly Prepare.count
        (Handler.createEntry (allocate true) (build true) Err.invalidArgument) Err.invalidArgument :=
      congrArg (fun run => exactly Prepare.count run Err.invalidArgument) (funext fun _ => DslEvent.verifiedBody_eq ..)
    rw [← eq]
    simp [rows, opcode]

private theorem safe (receipt : Bool) (slot : UInt64) : (build receipt slot).toUpdateN.Safe :=
  (build receipt slot).toVerifiedHandlerN.safe (tSpecs := nofun)
    nofun nofun nofun nofun (fun _ _ _ _ _ _ _ _ _ => nofun)

private theorem bounded (receipt : Bool) (slot : UInt64) : (build receipt slot).toUpdateN.Bounded := by
  cases receipt
  · exact Reads.prepareBookBounded slot
  · exact Reads.prepareTicketBounded slot

private theorem seen {receipt : Bool} (d : Make (opcode receipt)) (v : Prepared)
    (read : (build receipt d.c.slot).read.eval d.inputs = .ok v) :
    d.ix.size = 41 ∧ v = ⟨d.payer.key, byteArrayReadPubkey d.ix 9⟩ := by
  rw [← d.ix_size_iff 41 (by decide)]
  query_ok [build, prepare, DslPubkeyQuery.readKey, DslPubkeyQuery.argPubkey] at read
  exact ⟨read.1, read.2.symm⟩

private theorem required (receipt : Bool) :
    Required (opcode receipt) (build receipt) (allocate receipt) := by
  have route := Program.routes (row receipt)
  refine ⟨Attempt.exactlyOf
    (inner := Handler.createEntry (allocate receipt) (build receipt) Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed route ok), ?_⟩
  intro d ok
  obtain ⟨met, made⟩ := d.met_create_routed (build receipt) route (safe receipt _) (bounded receipt _) nofun ok
  obtain ⟨v, r, read, plan⟩ := met.reads
  exact ⟨(seen d v read).1, met, (made v r read plan).address⟩

private theorem sufficient (receipt : Bool) :
    Sufficient (opcode receipt) (build receipt) (allocate receipt) := by
  intro d len met can
  exact d.meets_create_routed (build receipt) (Program.routes (row receipt)) (safe receipt _) (bounded receipt _)
    (fun _ member => nomatch member) (Nat.le_of_eq len.symm) met can nofun

theorem payerEmpty (receipt : Bool) (d : Make (opcode receipt)) (ok : d.ok) :
    0 < missing d.c.rent d.cell (bytes receipt) → d.payer.old.data.size = 0 := by
  obtain ⟨met, created⟩ := d.met_create_routed (build receipt) (Program.routes (row receipt))
    (safe receipt _) (bounded receipt _) nofun ok
  obtain ⟨v, r, read, plan⟩ := met.reads
  have it := created _ _ read plan
  cases receipt <;> exact fun h => it.created.payerEmpty (Nat.lt_of_sub_pos h)

private theorem made (receipt : Bool) : Made (opcode receipt) (tag receipt) (bytes receipt) := by
  intro d ok
  obtain ⟨met, created⟩ := d.met_create_routed (build receipt) (Program.routes (row receipt))
    (safe receipt _) (bounded receipt _) nofun ok
  obtain ⟨v, r, read, plan⟩ := met.reads
  have it := created _ _ read plan
  obtain ⟨_, rfl⟩ := seen d v read
  have canonical := (d.address_iff (allocate receipt).owned).mp it.address
  have seeds : (allocate receipt).address.flatBytes d.inputs =
      u32ToLeBytes (tag receipt) ++ pubkeyToBytes d.payer.key ++ u64ToLeBytes (byteArrayReadU64 d.ix 1) := by
    cases receipt <;> exact List.append_nil _
  rw [seeds] at canonical
  let header : Prepared := ⟨d.payer.key, byteArrayReadPubkey d.ix 9⟩
  have cell : Created d.c d.committed d.pid d.payer.key d.cell.key (bytes receipt) (Prepared.init header).words := by
    cases receipt <;> exact it.created
  obtain ⟨fresh, paid, stays, data⟩ := d.created ok (payer := Prepare.payer) (record := Prepare.cell)
    cell id Prepared.readBytes
  have fits : 72 ≤ (DslCreateRecord.zeroData (bytes receipt)).size := by cases receipt <;> decide
  have wrote : WroteBut d.c d.committed d.pid [] [d.payer.key, d.cell.key] := by cases receipt <;> exact it.wrote
  refine ⟨?_, ?_, ?_, fresh, stays, paid, ?_, ?_, it.calls,
    d.onlyChanges wrote (fun _ no => nomatch no) (fun _ mem => mem)⟩
  · cases receipt <;> exact it.signed
  · cases receipt <;> exact it.system
  · cases receipt <;> exact canonical
  · exact (congrArg Prepared.readBytes data).trans (Prepared.readBytes_init _ header fits)
  · exact (congrArg (fun a => byteArrayReadU32 a 0) data).trans (Prepared.init_marker _ header fits)

private theorem cancelRow : ((28 : UInt8), exactly Cancel.count
    (Handler.entry (fun t => (cancelBase t).closes 0 Cancel.payer) getClockSlot Err.invalidArgument)
      Err.invalidArgument) ∈ rows := by
  have eq : cancelPreparation = exactly Cancel.count
      (Handler.entry (fun t => (cancelBase t).closes 0 Cancel.payer) getClockSlot Err.invalidArgument)
        Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem cancelSafe (slot : UInt64) : (cancelBase slot).toUpdateN.Safe := by
  refine (cancelBase slot).toVerifiedHandlerN.safe
    (tSpecs := fun _ => cancelSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro _ member
  cases member

private theorem cancellable (d : Drop) : d.ok ↔ Cancellable d := by
  have route := Program.routes cancelRow
  have target : (cancelBase d.c.slot).Writable ((cancelBase d.c.slot).targets 0) :=
    ⟨_, .head _, rfl, rfl⟩
  have dest : (cancelBase d.c.slot).Writable Cancel.payer := ⟨_, .tail _ (.head _), rfl, rfl⟩
  have separate : (cancelBase d.c.slot).targets 0 ≠ Cancel.payer := by change Cancel.cell ≠ Cancel.payer; decide
  constructor
  · intro ok
    exact d.met_closes_routed cancelBase 0 Cancel.payer route (cancelSafe _) (Reads.cancelPreparationBounded _)
      target dest separate (fun _ _ _ => rfl) (fun _ => ⟨_, .head _, rfl, rfl⟩) ok
  · rintro ⟨met, room⟩
    exact d.meets_closes_routed cancelBase 0 Cancel.payer route (cancelSafe _) (Reads.cancelPreparationBounded _)
      target dest separate (fun _ _ _ => rfl) (fun _ => ⟨_, .head _, rfl, rfl⟩)
      (fun _ member => nomatch member) d.opcode.1 met room

theorem onlyIf : OnlyIf := by
  refine ⟨required false, required true, ?_, fun d => (cancellable d).mp⟩
  exact Attempt.exactlyOf (inner := Handler.entry cancelHandler getClockSlot Err.invalidArgument)
    (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes cancelRow) ok

theorem works : Works := ⟨sufficient false, sufficient true, fun d => (cancellable d).mpr⟩

theorem effect : Effect := by
  refine ⟨made false, made true, ?_⟩
  intro d ok
  have met := ((cancellable d).mp ok).1
  have record := met.specs _ (.head _)
  have signed : d.key Cancel.payer ∈ d.sg :=
    of_decide_eq_true ((met.specs _ (.tail _ (.head _))).signer rfl)
  obtain ⟨v, _, read, _⟩ := met.reads
  cases v
  query_ok [cancelBase, Prepared.q.payer, Query.size] at read
  obtain ⟨_, payer, sizes⟩ := read
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Program.routes cancelRow) ok) (by decide)
  obtain ⟨closed, new, paid, frame, _⟩ := Handler.closes_effect cancelBase 0 Cancel.payer d
    (cancelSafe _) (Reads.cancelPreparationBounded _)
    ⟨_, .head _, rfl, rfl⟩ ⟨_, .tail _ (.head _), rfl, rfl⟩ (by change Cancel.cell ≠ Cancel.payer; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.lamports rfl) ok ran
  refine ⟨signed, payer.symm, record.tag 0 Prepared.marker rfl, ?_, closed Prepared.readBytes, paid, new, frame⟩
  have small : d.cell.old.data.size < 2^64 := by
    have := d.fits.2.1 (d.metas[Cancel.cell.val]'(Nat.lt_of_lt_of_le Cancel.cell.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized {n : UInt64} (h : UInt64.ofNat d.cell.old.data.size = n) : d.cell.old.data.size = n.toNat := by
    rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  exact Or.imp sized sized sizes

theorem promises : Promises := ⟨onlyIf, works, effect⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Preparation."

end Percolator.Conditional.Proofs.Preparation
