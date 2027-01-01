import Percolator.Conditional.Proofs.ReachableStack
import Percolator.Conditional.Audit.GovernanceVetoWorks
import Percolator.Conditional.Proofs.GovernanceVeto

/-! # A successful two-stage delivery suffices for the real instruction -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceVetoWorks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslStageRunKit
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceVetoWorks
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT)

namespace Setup

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The forward proof of SDK `Handler.entryPda_runs`, keeping also the
    stack height, clock and CPI handler needed by the two stages. -/
private theorem entered {k n : Nat} {len : UInt64} {α β : Type} {check : PdaGate (Fin n)}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {dupErr : UInt64}
    {owned : check.seeds.prog = .program} {pid : Pubkey} {st : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (bounded : check.bounded (trailingInputs c ms sg ix pid (prefixIndex n count) n))
    (accepted : check.matchesPda (trailingInputs c ms sg ix pid (prefixIndex n count) n) = true) :
    ∃ w : SvmState, MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False) ∧ SameRecord st w ∧
      w.stackSp = STACK_MEM_HI - 184 ∧ w.cpiHandler = st.cpiHandler ∧
      w.callerProgramId = st.callerProgramId ∧ w.sysvars = st.sysvars ∧
      Handler.entryPda check h dupErr owned ACC_MEM_LO st =
        (h (check.signer (trailingInputs c ms sg ix pid (prefixIndex n count) n)) c.slot).run (pure c.slot)
          (trailingCursor (canonical bounds pid) (prefixIndex n count) n) w := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have clean : MemStackOr b.sPre st (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 x (trailingCursor b idx n) st :=
    decodeTrailing b idx full clean (Nat.zero_le _) n count
  have hi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    exact Nat.le_refl _
  obtain ⟨s1, checked, frame1, meta1, sp1, -⟩ := check.exec decodes bounded (by
    rw [stack]
    decide) (by
    rw [stack]
    decide) (check.ptrsAbove_slots b idx full hi _ _ bounded)
  rw [show check.matchesPda x = true from accepted] at checked
  rw [stack] at sp1
  obtain ⟨slot, w, clock, is, -⟩ := fwd_getClockSlot s1 (by
    unfold MathSpecs.StackRoom
    rw [sp1]
    decide) (by
    rw [sp1]
    decide)
  obtain rfl : slot = c.slot := is.trans (meta1.1.trans now)
  have shape := getClockSlot_frame clock.run
  refine ⟨w, fun a ha => (clock.mem a ha).trans ((frame1 a ha).trans (clean a ha)),
    (check.quiet _ _ _ _ checked).trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  · rw [shape]
    exact meta1.2.2.2.2.2
  · rw [shape]
    exact meta1.2.2.2.2.1
  · have record := check.quiet _ _ _ _ checked
    rw [shape]
    change s1.sysvars = st.sysvars
    simp only [SvmState.sysvars, meta1.1, meta1.2.1, record.rent]
  · unfold Handler.entryPda
    rw [withPrefixTrailing_run n dupErr _ b valid count full]
    unfold runWithSigner runWithPda
    exact (CheckedDispatch.bind_ok checked).trans (CheckedDispatch.bind_ok clock.run)

end Setup

private def firstStage (sig : PdaSigner (Fin count)) (s : Challenge.State)
    (slot : UInt64) (r : Close.Result) (p : Cursor (Fin count)) : SolanaM Unit :=
  if r.burn != 0 then burnCall.toAfterSigned sig s slot r p else pure ()

private def lastStage (s : Challenge.State) (slot : UInt64) (r : Close.Result)
    (p : Cursor (Fin count)) : SolanaM Unit :=
  if Challenge.deliver r.outcome s.clock.scheduled then
    if s.action == SET_RATE then (Challenge.revoke 8).toAfter s slot r p
    else if s.action == SET_WEIGHT then (Challenge.revoke 10).toAfter s slot r p
    else (Challenge.revoke 11).toAfter s slot r p
  else pure ()

private theorem resume (sig : PdaSigner (Fin count)) (s : Challenge.State)
    (slot : UInt64) (r : Close.Result) (p : Cursor (Fin count)) (before mid done : SvmState)
    (one : if r.burn != 0 then burnCall.toAfterSigned sig s slot r p before = .ok () mid
       else before = mid)
    (two : if Challenge.deliver r.outcome s.clock.scheduled then
        (Challenge.revoke (opcode s)).toAfter s slot r p mid = .ok () done
       else mid = done) :
    (Challenge.finish sig slot).after s slot r p before = .ok () done := by
  have seq : (Challenge.finish sig slot).after s slot r p =
      (firstStage sig s slot r p >>= fun _ => lastStage s slot r p) := by
    cases paid : (r.burn != 0) <;>
      simp only [Challenge.finish, firstStage, lastStage, paid, Bool.false_eq_true, ↓reduceIte] <;> rfl
  rw [seq]
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨(), mid, ?_, ?_⟩
  · unfold firstStage
    split at one
    · next paid => rw [ite_eq_left paid]; exact one
    · next free => rw [ite_eq_right free]; cases one; rfl
  · unfold lastStage
    split at two
    · next deliver =>
      rw [ite_eq_left deliver]
      unfold opcode at two
      split
      · next rate => rw [ite_eq_left rate] at two; exact two
      · next notRate =>
        rw [ite_eq_right notRate] at two
        split
        · next weight => rw [ite_eq_left weight] at two; exact two
        · next addition => rw [ite_eq_right addition] at two; exact two
    · next off => rw [ite_eq_right off]; cases two; rfl

private theorem burnSized : Handler.WellSized burnCall := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [burnCall, Close.burnSpec, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private theorem revokeSized (op : UInt8) : Handler.WellSized (Challenge.revoke op) := by
  have aligned : (((352 : UInt64) + 7) &&& 0xfffffffffffffff8) = 352 := by decide
  have ixAligned : (((8 : UInt64) + 7) &&& 0xfffffffffffffff8) = 8 := by decide
  refine ⟨ixAligned, fun _ _ _ => ?_, aligned, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [Challenge.revoke, BoundCpiSpecExt.unsigned]
    first
      | exact Nat.le_of_ble_eq_true rfl
      | split <;> first | exact Nat.le_of_ble_eq_true rfl | (split <;> exact Nat.le_of_ble_eq_true rfl)

private theorem continueSynced (d : Call) (s : Challenge.State) (r : Close.Result)
    (before mid done : SvmState) (prepared : BeforeCalls d s r before)
    (full : ∀ i, (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).nonDup
      (prefixIndex count d.enough i) = true)
    (one : if r.burn != 0 then burnCall.toAfterSigned (gate.signer d.inputs) s d.c.slot r
      (trailingCursor (canonical d.fits d.pid) (prefixIndex count d.enough) count) before = .ok () mid
      else before = mid)
    (two : if Challenge.deliver r.outcome s.clock.scheduled then
      (STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (Challenge.revoke (opcode s)).toAfter s d.c.slot r
        (trailingCursor (canonical d.fits d.pid) (prefixIndex count d.enough) count) mid = .ok () done
      else mid = done) : Synced d.c d.metas d.sg done := by
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let idx := prefixIndex count d.enough
  let p := trailingCursor b idx count
  obtain ⟨_, _, record, _, sp, memory, _⟩ := prepared
  have silent : before.cpiCalls = [] := record.calls
  have synced := Synced.of_data_writes memory silent
  have first : Synced d.c d.metas d.sg mid ∧ SlotsHeld b mid ∧ mid.callerSlots = b.sPre.callerSlots := by
    split at one
    · have kept := Handler.synced_declared_call burnSized synced (SlotsHeld.of_data_writes memory)
        record.dataLens memory d.fits full (signer := some (.checked (gate.signer d.inputs)))
        (a := s) (slot := d.c.slot) (new := r) (by
          rw [sp]
          change STACK_MEM_LO.toNat + 16 + 160 + 256 ≤ (STACK_MEM_HI - 184).toNat ∧
            (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat
          decide) one
      have tables := CallLinked.tables_invokeBoundExt burnCall.target burnCall.reserve burnCall.ixReserve
        (p.slot burnCall.progSlot) (burnCall.data s d.c.slot r) (burnCall.entries s d.c.slot r)
        (some (.checked (gate.signer d.inputs))) p burnCall.err before () mid one
      exact ⟨kept.1, kept.2, tables.2.trans record.dataLens⟩
    · subst mid
      exact ⟨synced, SlotsHeld.of_data_writes memory, record.dataLens⟩
  split at two
  · let spec := Challenge.revoke (opcode s)
    have sized := revokeSized (opcode s)
    have invoked : invokeBoundExt spec.target spec.reserve spec.ixReserve (p.slot spec.progSlot)
        (spec.data s d.c.slot r) (spec.entries s d.c.slot r) none p spec.err mid = .ok () done := two.2
    exact (first.1.of_invokeBoundExt first.2.1
      (fun e _ => ⟨idx e.1, PassedCall.every_full (full e.1), rfl⟩) first.2.2
      sized.ixAligned (sized.ixFits s d.c.slot r) sized.aligned (sized.sized s d.c.slot r)
      (by
        refine ⟨?_, two.1.2⟩
        change STACK_MEM_LO.toNat + 8 + 0 + 352 ≤ mid.stackSp.toNat
        have := two.1.1
        omega) invoked).1
  · subst done
    exact first.1

private theorem apart (d : Call) (s : Challenge.State) (r : Close.Result)
    (seen : Observed d s r) :
    ∀ p ∈ (Challenge.finish (gate.signer d.inputs) d.c.slot).distinct,
      d.key p.1 ≠ d.key p.2 := by
  intro p member
  refine d.apart_of_distinct seen.1 seen.2.1 ?_
  change p ∈ [(decision, config), (decision, proposal), (decision, target), (config, proposal),
    (config, target), (proposal, target), (decision, original)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem works : Works := by
  intro d s r long bounded seen ready
  have separate := apart d s r seen
  obtain ⟨n, distinct, pda, specs, read, computed⟩ := seen
  have unique : ((d.metas.take count).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq n)]
    exact distinct
  let input : StrictInput.Prefix count d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let idx := prefixIndex count d.enough
  let p := trailingCursor b idx count
  let sig := gate.signer d.inputs
  have full : ∀ i, b.nonDup (idx i) = true := fun i => input.full _ i.isLt
  obtain ⟨w, fresh, record, sp, cpi, caller, sys, runs⟩ :=
    Setup.entered Challenge.finish (dupErr := Err.invalidArgument) (check := gate) (owned := rfl)
      (st := d.start) (pid := d.pid) d.fits rfl rfl rfl d.enough unique bounded pda
  obtain ⟨before, only, memory, _, _, wrote, finish⟩ :=
    Handler.run_from (Challenge.finish sig d.c.slot) (GovernanceVeto.safe sig _)
      (Reads.finishVetoBounded sig _) d.fits d.enough full long specs separate read computed fresh
  have prepared : BeforeCalls d s r before := by
    refine ⟨?_, ?_, ?_, ?_, ?_, memory, wrote⟩
    · rw [only]
      exact cpi
    · rw [only]
      exact caller
    · rw [only]
      exact record.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [only]
      exact sys
    · rw [only]
      exact sp
  obtain ⟨mid, one, second⟩ := ready before prepared
  obtain ⟨done, two⟩ : ∃ done : SvmState,
      if Challenge.deliver r.outcome s.clock.scheduled then
        (STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
        (Challenge.revoke (opcode s)).toAfter s d.c.slot r p mid = .ok () done
      else mid = done := by
    by_cases send : Challenge.deliver r.outcome s.clock.scheduled = true
    · obtain ⟨done, run⟩ := second send
      have room : STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        split at one
        · exact ReachableStack.room d s r before mid prepared one
        · rw [← one, prepared.2.2.2.2.1]
          decide
      exact ⟨done, by rw [ite_eq_left send]; exact ⟨room, run⟩⟩
    · exact ⟨mid, by rw [ite_eq_right send]⟩
  have synced := continueSynced d s r before mid done prepared full one two
  obtain ⟨last, ran, _, _, logs, shape⟩ := finish done (resume sig s d.c.slot r p before mid done one (by
    split at two
    · next send => rw [ite_eq_left send]; exact two.2
    · next off => rw [ite_eq_right off]; exact two))
  have accepted : EndAccepted d.c d.metas d.sg d.pid last := shape ▸ synced.endAccepted
  refine ⟨last, ?_, accepted⟩
  have small : count < 2 ^ 64 := by decide
  rw [d.at_start (Program.routes GovernanceVeto.row),
    CheckedDispatch.exactly_run (st := d.start) d.fits rfl small, ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact runs.trans ran

theorem worksQuiet : WorksQuiet := by
  intro d s r long bounded seen zero off
  apply works d s r long bounded seen
  intro before _
  exact ⟨before, by simp [zero], by simp [off]⟩

theorem promises : Audit.GovernanceVetoWorks.Promises := ⟨works, worksQuiet⟩

#print axioms promises

end Percolator.Conditional.Proofs.GovernanceVetoWorks
