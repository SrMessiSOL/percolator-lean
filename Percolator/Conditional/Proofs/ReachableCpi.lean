import Percolator.Conditional.Proofs.ReachableBurn
import Percolator.Conditional.Proofs.ReachableStatus

/-! # Preservation over the two independent external calls of instruction 22

The writes are checked at the first boundary. The runtime preserves
accounts that belong to the caller and zeroes new assignments. Apply
both facts once per active stage, including a burn followed by a veto.
-/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.ReachableCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceBurn
open Percolator.Conditional.Audit.GovernanceVetoWorks (BeforeCalls)
open Percolator.Conditional.Proofs.GovernanceDelivery (named revokeSized)

open Percolator.Conditional.Proofs.ReachableFrame
open Percolator.Conditional.Proofs.ReachableKey (lift callKey)
open Percolator.Conditional.Proofs.GovernanceBurn (burnSized)

private def From (d : Call) (c : Chain) : Prop :=
  Change d.pid d.c c ∧ ∀ k, Shape d.pid c k → Shape d.pid d.c k

private theorem carry {d : Call} {c m : Chain} (links : Linked d.pid d.c)
    (previous : From d c) (keeps : OursKept d.pid c m ∧ GivenZero d.pid c m) : From d m :=
  ⟨lift links previous.1 previous.2 keeps.1 keeps.2,
    fun k h => previous.2 k ((callKey (linkedAfter links previous.1) keeps.1 keeps.2 k).back h)⟩

theorem op22 (d : Call) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, s, r, seen, _⟩ := GovernanceVeto.onlyIf.2 d ok
  have other := ReachableVeto.other22 d s r seen links
  have spl := (ReachableStatus.publishFields d decision terms config proposal escrow mint token s.market
    (ReachableVeto.identifies seen).1).2.2.2
  have externalToken : d.key token ≠ d.pid := fun eq => notToken (eq.symm.trans spl)
  have initialChange := ReachableStatus.before22 d s r seen notSystem links
  obtain ⟨n, apart, _, _, read, computed⟩ := seen
  obtain ⟨post, run, endOK⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run endOK]
  have small : count < 2 ^ 64 := by decide
  rw [d.at_start (Program.routes GovernanceVeto.row),
    CheckedDispatch.exactly_run (st := d.start) d.fits rfl small, ite_eq_right (by omega),
    ite_eq_right (by omega)] at run
  obtain ⟨_, b, w, _, _, full, _, _, _, fresh, sp, slot, caller, handler, record, ran, unix⟩ :=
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
  let spec := Challenge.revoke (opcode s)
  let initial := slotsListN 4 fun i => idx (h.targets i)
  have active : ∀ i ∈ initial, metaIsWritable d.metas (bundle.key i) = true := by
    intro i at_
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp at_
    exact writes j
  have low : before.stackSp = STACK_MEM_HI - 184 := by rw [only]; exact sp
  have lens : before.callerSlots = bundle.sPre.callerSlots := by rw [only]; exact record.dataLens
  have clock : before.sysvars = d.c.sysvars := by
    rw [only]
    change w.sysvars = d.c.sysvars
    have time : w.unixTimestamp = d.c.unixTimestamp := unix
    have rent : w.rent = d.c.rent := record.rent
    simp only [SvmState.sysvars, Chain.sysvars, slot, time, rent]
  have cpi : before.cpiHandler = d.cpi := by rw [only]; exact handler
  have prepared : BeforeCalls d s r before := by
    refine ⟨cpi, ?_, ?_, clock, low, memory, wrote⟩
    · rw [only]; exact caller
    · rw [only]; exact record.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pre : From d (commitIx d.c d.metas d.sg before) := initialChange _ wrote
  have every : ∀ j : Fin d.metas.length, ((txAccSpecs d.c d.metas d.sg)[j.val]'(
      (txAccSpecs_length d.c d.metas d.sg).symm ▸ j.isLt)).isDup = false → bundle.nonDup j = true := by
    intro j _
    let i : Fin count := ⟨j.val, n ▸ j.isLt⟩
    exact full i
  have policy : CpiPolicyNested d.pid before.cpiHandler := cpi.symm ▸ d.policy
  have table : before.linkedCalleeProgs = d.linked := by rw [only]; exact record.linked
  have pinned : PinnedUnlinked before.linkedCalleeProgs := table.symm ▸ d.unlinked
  have endState : From d (commitIx d.c d.metas d.sg done) := by
    split at first
    · have firstFacts := Handler.ours_kept_by_call (spec := burnCall) (v := s) (new := r)
        (slot := d.c.slot) (signer := some (.checked sig)) (err := burnCall.err)
        (dirty := initial) (done := mid) burnSized bundle every d.enough full memory
        (by rw [low]; change STACK_MEM_LO.toNat + 16 + 160 + 256 ≤ (STACK_MEM_HI - 184).toNat ∧
              (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat; decide)
        policy pinned externalToken lens first
      have middle := carry links pre firstFacts
      split at last
      · obtain ⟨kept, room, _, handler', _⟩ :=
          ReachableBurn.tokenFrame d s r n apart full active before mid prepared first
        let p := trailingCursor bundle idx count
        have invoked : invokeBoundExt burnCall.target burnCall.reserve burnCall.ixReserve (p.slot burnCall.progSlot)
            (burnCall.data s d.c.slot r) (burnCall.entries s d.c.slot r) (some (.checked sig)) p
            burnCall.err before = .ok () mid := first
        have tables := CallLinked.tables_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ invoked
        exact carry links middle (Handler.ours_kept_by_call (spec := spec) (v := s) (new := r)
          (slot := d.c.slot) (signer := none) (err := spec.err) (dirty := dirty d) (done := done)
          (revokeSized (opcode s)) bundle every d.enough full kept room
          (handler'.symm ▸ policy) (tables.1.symm ▸ pinned) other (tables.2.trans lens) last)
      · exact last ▸ middle
    · subst mid
      split at last
      · exact carry links pre (Handler.ours_kept_by_call (spec := spec) (v := s) (new := r)
          (slot := d.c.slot) (signer := none) (err := spec.err) (dirty := initial) (done := done)
          (revokeSized (opcode s)) bundle every d.enough full memory
          (by rw [low]; change STACK_MEM_LO.toNat + 360 ≤ (STACK_MEM_HI - 184).toNat ∧
                (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat; decide)
          policy pinned other lens last)
      · exact last ▸ pre
  have same (k : Pubkey) : d.committed.acctOrEmpty k = (commitIx d.c d.metas d.sg done).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [committed, agree]
  apply lift links endState.1 endState.2
  · intro k _
    rw [same]
    exact ⟨rfl, UInt64.le_refl _⟩
  · intro k before now
    exact absurd ((congrArg ChainAcct.owner (same k)).symm.trans now) before

end Percolator.Conditional.Proofs.ReachableCpi
