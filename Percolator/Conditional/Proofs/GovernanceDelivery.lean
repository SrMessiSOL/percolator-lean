import Percolator.Conditional.Audit.GovernanceDelivery
import Percolator.Conditional.Proofs.GovernanceVeto

/-! # A direct cancellation reached the registered distributor

Specialize the SDK's `Handler.answered_of_spec` to the PDA prefix and
the branch where the optional SPL instruction is skipped.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceDelivery
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceDelivery

theorem revokeSized (op : UInt8) : Handler.WellSized (Challenge.revoke op) := by
  have aligned : (((352 : UInt64) + 7) &&& 0xfffffffffffffff8) = 352 := by decide
  have ixAligned : (((8 : UInt64) + 7) &&& 0xfffffffffffffff8) = 8 := by decide
  refine ⟨ixAligned, fun _ _ _ => ?_, aligned, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [Challenge.revoke, BoundCpiSpecExt.unsigned]
    first
      | exact Nat.le_of_ble_eq_true rfl
      | split <;> first | exact Nat.le_of_ble_eq_true rfl | (split <;> exact Nat.le_of_ble_eq_true rfl)

theorem named (d : Call) (s : Challenge.State) (r : Close.Result) :
    Handler.calledWith d.inputs (Challenge.revoke (opcode s)) s d.c.slot r = sent d (opcode s) ∧
    ((Challenge.revoke (opcode s)).data s d.c.slot r).toBytes = [opcode s] := by
  unfold opcode
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem acceptance : Acceptance := by
  rintro d s r ⟨ok, seen, zero, won, scheduled⟩ listed
  have deliver : Challenge.deliver r.outcome s.clock.scheduled = true := by
    simp [Challenge.deliver, won, scheduled]
  obtain ⟨n, _, _, _, read, computed⟩ := seen
  obtain ⟨post, run, endOK⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run endOK]
  have small : count < 2 ^ 64 := by decide
  rw [d.at_start (Program.routes GovernanceVeto.row),
    CheckedDispatch.exactly_run (st := d.start) d.fits rfl small, ite_eq_right (by omega),
    ite_eq_right (by omega)] at run
  obtain ⟨_, b, w, is, unique, full, _, _, _, fresh, sp, slot, _, handler, record, ran, unix⟩ :=
    Handler.entryPda_checked Challenge.finish (pid := d.pid) (st := d.start)
      d.fits rfl rfl rfl run small
  subst b
  let sig := gate.signer d.inputs
  let h := Challenge.finish sig d.c.slot
  let bundle := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let idx := prefixIndex count d.enough
  obtain ⟨v, new, before, done, _, _, _, read', computed', _, _, _, only, memory, wrote,
      step, agree, _, writes, _⟩ :=
    Handler.ran_parsed h (GovernanceVeto.safe sig _) (Reads.finishVetoBounded sig _)
      bundle d.enough full fresh ran
  have eq : v = s := Except.ok.inj (read'.symm.trans read)
  subst v
  have eq : new = r := Except.ok.inj (computed'.symm.trans computed)
  subst new
  obtain ⟨mid, first, last⟩ := GovernanceVeto.stages sig s d.c.slot r
    (trailingCursor bundle idx count) before done step
  have same : before = mid := by simpa [zero] using first
  subst mid
  rw [ite_eq_left deliver] at last
  let spec := Challenge.revoke (opcode s)
  let dirty := slotsListN 4 fun i => idx (h.targets i)
  have active : ∀ i ∈ dirty, metaIsWritable d.metas (bundle.key i) = true := by
    intro i at_
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp at_
    exact writes j
  have low : before.stackSp = STACK_MEM_HI - 184 := by rw [only]; exact sp
  have grants : before.callerSlotPrivileges = bundle.sPre.callerSlotPrivileges := by
    rw [only]
    exact record.privileges
  have lens : before.callerSlots = bundle.sPre.callerSlots := by rw [only]; exact record.dataLens
  have clock : before.sysvars = d.c.sysvars := by
    rw [only]
    change w.sysvars = d.c.sysvars
    have time : w.unixTimestamp = d.c.unixTimestamp := unix
    have rent : w.rent = d.c.rent := record.rent
    simp only [SvmState.sysvars, Chain.sysvars, slot, time, rent]
  obtain ⟨mem, inv, mem', shown, accepted, _, _, keeps, _⟩ :=
    Handler.answered_of_spec (spec := spec) (dirty := dirty) (v := s) (slot := d.c.slot)
      (new := r) (signer := none) (err := spec.err) (done := done)
      (revokeSized (opcode s)) d.fits d.enough unique active (fun _ => Or.inl rfl)
      memory (by
        rw [low]
        change STACK_MEM_LO.toNat + 8 + 0 + 352 ≤ (STACK_MEM_HI - 184).toNat ∧
          (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat
        decide) grants lens clock last
  have cpi : before.cpiHandler = d.cpi := by rw [only]; exact handler
  have linked : before.linkedCalleeProgs = d.linked := by rw [only]; exact record.linked
  have returned := keeps rfl (linked.symm ▸ listed)
  rw [← (named d s r).1, ← (named d s r).2]
  refine ⟨_, mem, inv, mem', wrote, shown, cpi ▸ accepted, ?_⟩
  intro i a info declared here wants kept
  have equal : d.committed.acctOrEmpty a.1 = (commitIx d.c d.metas d.sg done).acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [committed, agree]
  rw [equal]
  exact returned i a info declared here wants kept

#print axioms acceptance

end Percolator.Conditional.Proofs.GovernanceDelivery
