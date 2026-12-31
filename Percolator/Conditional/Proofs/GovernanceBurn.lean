import Percolator.Conditional.Audit.GovernanceBurn
import Percolator.Conditional.Proofs.GovernanceDelivery

/-! # The two CPI answers belong to the same settlement -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceBurn
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceBurn
open Percolator.Conditional.Audit.GovernanceVetoWorks (BeforeCalls)
open Percolator.Conditional.Proofs.GovernanceDelivery (named revokeSized)

private theorem burnSized : Handler.WellSized burnCall := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [burnCall, Close.burnSpec, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private theorem unmodified (c : Chain) (pid : Pubkey) : Wrote c c pid [] :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ h _ => h, fun _ _ => rfl, rfl, rfl⟩

private theorem debit (d : Call) (s : Challenge.State) (r : Close.Result) (paid : Chain)
    (n : d.metas.length = count) (distinct : d.Distinct)
    (received : AcceptedCall d.cpi splTokenProgId (SplBurn.data r.burn)
      (SplBurn.accounts (d.key escrow) (d.key mint) (d.key authority)) d.pid
      (changes d s r) d.c paid) :
    Audit.GovernanceBurn.Burned d r paid := by
  obtain ⟨first, mem, inv, mem', wrote, shown, accepted, answered⟩ := received
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, burn⟩ := SplBurn.shown shown
    rw [burn.op]
    decide
  rw [d.policy.token_call shown.program op] at accepted
  have burned := SplBurn.burned shown (d.apart_of_distinct n distinct (by decide))
    (d.apart_of_distinct n distinct (by decide)) accepted answered
  have left : d.key escrow ∉ (changes d s r).map Prod.fst := by
    simp only [changes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide),
      d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
  have supply : d.key mint ∉ (changes d s r).map Prod.fst := by
    simp only [changes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide),
      d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
  unfold Audit.GovernanceBurn.Burned
  rw [← wrote.others _ left, ← wrote.others _ supply]
  exact ⟨burned.left, burned.supply⟩

private theorem disjoint (s : Challenge.State) (slot : UInt64) (r : Close.Result) (op : UInt8) :
    ∀ e ∈ ((Challenge.revoke op).entries s slot r).list, e.1 ≠ escrow ∧ e.1 ≠ mint := by
  simp only [Challenge.revoke, BoundCpiSpecExt.unsigned]
  split
  · decide
  · split <;> decide

/-- The distributor cannot overwrite either of the two token balances. -/
private theorem retained (d : Call) (s : Challenge.State) (r : Close.Result)
    (mid done : SvmState) (n : d.metas.length = count) (distinct : d.Distinct)
    (full : ∀ i, (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).nonDup
      (prefixIndex count d.enough i) = true)
    (kept : MemStackOr (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).sPre mid
      (dirtyData (canonical d.fits d.pid) (dirty d)))
    (room : STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (last : (Challenge.revoke (opcode s)).toAfter s d.c.slot r
      (trailingCursor (canonical d.fits d.pid) (prefixIndex count d.enough) count) mid = .ok () done)
    (agree : ∀ q, d.committed.accts q = (commitIx d.c d.metas d.sg done).accts q)
    (balances : Audit.GovernanceBurn.Burned d r (commitIx d.c d.metas d.sg mid)) :
    Audit.GovernanceBurn.Burned d r d.committed := by
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let idx := prefixIndex count d.enough
  let spec := Challenge.revoke (opcode s)
  let p := Query.slotCursor b idx
  have sized := revokeSized (opcode s)
  have run := (congrFun (Handler.invoke_trailing spec.target spec.reserve spec.ixReserve
    (p.slot spec.progSlot) (spec.data s d.c.slot r) (spec.entries s d.c.slot r) none p
    ⟨b.slotPtr count, UInt64.ofNat (d.metas.length - count)⟩ spec.err) mid).symm.trans last
  have same (i : Fin count) (asset : i = escrow ∨ i = mint) :
      d.committed.acctOrEmpty (d.key i) = (commitIx d.c d.metas d.sg mid).acctOrEmpty (d.key i) := by
    have free : ∀ e ∈ (spec.entries s d.c.slot r).list, e.2.1 = true → b.key (idx e.1) ≠ d.key i := by
      intro e member _
      have other := disjoint s d.c.slot r (opcode s) e member
      apply d.apart_of_distinct n distinct (i := e.1) (j := i)
      rcases asset with rfl | rfl
      · exact other.1
      · exact other.2
    have committed : (commitIx d.c d.metas d.sg done).accts (d.key i) =
        (commitIx d.c d.metas d.sg mid).accts (d.key i) := by
      refine commitIx_agree d.fits (fun j hj key nodup y lo hi => ?_) (fun j hj key nodup => ?_)
      · exact slot_kept (b := b) (idx := idx) (target := spec.target) (program := spec.progSlot)
          (signer := none) (mid := mid) (post := done) (err := spec.err)
          full sized.ixAligned (sized.ixFits s d.c.slot r) sized.aligned
          (sized.sized s d.c.slot r) room kept run free hj key nodup d.fits y lo hi
      · exact (len_after_writes b kept hj nodup).trans (by rw [key])
    unfold Chain.acctOrEmpty
    rw [agree, committed]
  unfold Audit.GovernanceBurn.Burned
  rw [same escrow (.inl rfl), same mint (.inr rfl)]
  exact balances

theorem acceptance : Acceptance := by
  rintro d s r ⟨ok, seen, positive, won, scheduled⟩ frame listed
  have deliver : Challenge.deliver r.outcome s.clock.scheduled = true := by
    simp [Challenge.deliver, won, scheduled]
  obtain ⟨n, apart, _, specs, read, computed⟩ := seen
  obtain ⟨post, run, endOK⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [d.result_of_run run endOK]
  have small : count < 2 ^ 64 := by decide
  rw [d.at_start (Program.routes GovernanceVeto.row),
    CheckedDispatch.exactly_run (st := d.start) d.fits rfl small, ite_eq_right (by omega),
    ite_eq_right (by omega)] at run
  obtain ⟨_, b, w, is, unique, full, _, _, _, fresh, sp, slot, caller, handler, record, ran, unix⟩ :=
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
  rw [ite_eq_left (show (r.burn != 0) = true by simpa using positive)] at first
  rw [ite_eq_left deliver] at last
  let spec := Challenge.revoke (opcode s)
  let initial := slotsListN 4 fun i => idx (h.targets i)
  have active : ∀ i ∈ initial, metaIsWritable d.metas (bundle.key i) = true := by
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
  have cpi : before.cpiHandler = d.cpi := by rw [only]; exact handler
  have prepared : BeforeCalls d s r before := by
    refine ⟨cpi, ?_, ?_, clock, low, memory, wrote⟩
    · rw [only]; exact caller
    · rw [only]; exact record.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let p := trailingCursor bundle idx count
  have invoked : invokeBoundExt burnCall.target burnCall.reserve burnCall.ixReserve (p.slot burnCall.progSlot)
      (burnCall.data s d.c.slot r) (burnCall.entries s d.c.slot r) (some (.checked sig)) p
      burnCall.err before = .ok () mid := first
  have tokenKey : d.key token = splTokenProgId := by
    have wanted := CallRecord.program_wanted invoked
    exact ((bundle.slot_hdr_info_of_unchanged (full token)
      (bundle.hdr_unchanged_of_inDirtyDataSlots memory (full token))).1.symm.trans wanted :)
  let paid := commitIx d.c d.metas d.sg mid
  have received : AcceptedCall d.cpi splTokenProgId (SplBurn.data r.burn)
      (SplBurn.accounts (d.key escrow) (d.key mint) (d.key authority)) d.pid
      (changes d s r) d.c paid := by
    obtain ⟨mem, inv, mem', shown, accepted, answered, _⟩ :=
      Handler.answered_of_spec (spec := burnCall) (dirty := initial) (v := s) (slot := d.c.slot)
        (new := r) (signer := some (.checked sig)) (err := burnCall.err) (done := mid)
        burnSized d.fits d.enough unique active (fun _ => Or.inr ⟨sig, rfl⟩) memory (by
          rw [low]
          change STACK_MEM_LO.toNat + 16 + 160 + 256 ≤ (STACK_MEM_HI - 184).toNat ∧
            (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat
          decide) grants lens clock first
    rw [← tokenKey]
    exact ⟨_, mem, inv, mem', wrote, shown, cpi ▸ accepted, answered⟩
  have balances := debit d s r paid n apart received
  obtain ⟨kept, room, privileges, handler', time⟩ := frame before mid prepared first
  have tables := CallLinked.tables_invokeBoundExt _ _ _ _ _ _ _ _ _ _ _ _ invoked
  have linked : mid.linkedCalleeProgs = d.linked := by
    rw [tables.1, only]
    exact record.linked
  have writable : ∀ i ∈ dirty d, metaIsWritable d.metas (bundle.key i) = true := by
    intro i at_
    change i ∈ idx escrow :: idx mint :: initial at at_
    rcases List.mem_cons.mp at_ with rfl | other
    · exact (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).writable rfl
    rcases List.mem_cons.mp other with rfl | rest
    · exact (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))).writable rfl
    exact active i rest
  obtain ⟨mem, inv, mem', shown, accepted, _, _, keeps, _⟩ :=
    Handler.answered_of_spec (spec := spec) (dirty := dirty d) (v := s) (slot := d.c.slot)
      (new := r) (signer := none) (err := spec.err) (done := done)
      (revokeSized (opcode s)) d.fits d.enough unique writable (fun _ => Or.inl rfl)
      kept room (privileges.trans grants) (tables.2.trans lens) (time.trans clock) last
  have returned := keeps rfl (linked.symm ▸ listed)
  refine ⟨retained d s r mid done n apart full kept room last (fun q => by rw [committed, agree]) balances,
    paid, rfl, balances, ?_⟩
  rw [← (named d s r).1, ← (named d s r).2]
  refine ⟨paid, mem, inv, mem', unmodified paid d.pid, shown, (handler'.trans cpi) ▸ accepted, ?_⟩
  intro i a info declared here wants length
  have equal : d.committed.acctOrEmpty a.1 = (commitIx d.c d.metas d.sg done).acctOrEmpty a.1 := by
    unfold Chain.acctOrEmpty
    rw [committed, agree]
  rw [equal]
  exact returned i a info declared here wants length

#print axioms acceptance

end Percolator.Conditional.Proofs.GovernanceBurn
