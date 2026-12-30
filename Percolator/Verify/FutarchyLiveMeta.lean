import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.CallLinked

/-! Caller metadata and stack budget across a declared CPI. -/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.MathSpecs

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem liveStep {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.callerSlotPrivileges = u.callerSlotPrivileges ∧ t.sysvars = u.sysvars := by
  unfold CpiStep sysInvokeSignedC at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  exact ⟨rfl, rfl⟩

/-- The checked call spends at most the instruction buffer, signer table
    and account table reserves. No restriction on its account writes or
    its return payload is needed to propagate caller metadata. -/
theorem liveMeta {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    {signer : Option (CallSigner (Fin n))} {s t : SvmState} {err : UInt64}
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) err s = .ok () t) :
    StackStep s t (spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat) ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlots = s.callerSlots ∧ t.sysvars = s.sysvars ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let p := trailingCursor b idx n
  have distinct : HandlerContract.StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have above (i : Fin n) : ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have program := above spec.progSlot
  have small : (p.slot spec.progSlot).toNat + 88 < 2 ^ 64 := by
    have := (b.slot_info (full spec.progSlot)).2.1
    change (b.slotPtr (idx spec.progSlot).val).toNat + 88 < 2 ^ 64
    omega
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have start : (AccountView.keyPtr (p.slot spec.progSlot)).toNat = (p.slot spec.progSlot).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have far : s.stackSp.toNat ≤ (AccountView.keyPtr (p.slot spec.progSlot)).toNat := by omega
  have fits : (AccountView.keyPtr (p.slot spec.progSlot)).toNat + 32 ≤ 2 ^ 64 := by omega
  obtain ⟨_, _, w, u, trace, _, _, _, _, _, handler, linked, _, _, caller, privileges, lens, _, _, sys⟩ :=
    invokeBoundExt_spec_signer sized.ixAligned (sized.ixFits v slot new) sized.aligned (sized.sized v slot new)
      room (fun e _ => above e.1) far fits run
  obtain ⟨_, _, _, _, _, _, _, who, cpi⟩ := trace.signed.run.preserves_caller_meta
  obtain ⟨priv, clock⟩ := liveStep trace.signed.run
  refine ⟨?_, priv.trans privileges, (CallLinked.lens_of_step trace.signed.run).trans lens,
    clock.trans (trace.wire.sysvars.trans sys), (CallLinked.linked_of_step trace.signed.run).trans linked,
    cpi.trans handler, who.trans caller⟩
  obtain ⟨_, _, pre, step, sp, _⟩ := before_tables sized.ixAligned (sized.ixFits v slot new) room run
  let listed := (spec.entries v slot new).list
  have vcount : (toAccountViews p listed).length = listed.length := List.length_map _
  have mcount : (toMetaEntries p listed).length = listed.length := List.length_map _
  have table : 40 + 72 * listed.length ≤ spec.reserve.toNat := sized.sized v slot new
  have fit : 40 + 16 * (toMetaEntries p listed).length + 56 * (toAccountViews p listed).length ≤
      spec.reserve.toNat := by omega
  obtain ⟨_, _, _, _, effect⟩ := invokeSigned_spec sized.aligned fit ⟨by omega, by omega⟩ (by
    intro view mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    exact above e.1) step
  have spent := effect.stack
  unfold StackStep at spent ⊢
  omega

end Percolator.Futarchy.GovernanceBridge
