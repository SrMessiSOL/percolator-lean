import Percolator.Conditional.Proofs.GovernanceBurn
import Percolator.Conditional.Proofs.ReachableStack

/-! # An SPL burn leaves the frame needed for the distributor

Use the actual CPI tables to locate the two accounts. A successful burn
changes the escrow amount, possibly its delegate allowance, and the supply
on the mint. All these writes are inside the data ranges of the two slots.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableBurn
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceBurn
open Percolator.Conditional.Audit.GovernanceVetoWorks (BeforeCalls)

/-- The syscall leaves the invocation context in place for a following call. -/
private theorem caller {call : CpiCallArgs} {u t : SvmState} (step : CpiStep call 0 u t) :
    t.callerSlotPrivileges = u.callerSlotPrivileges ∧ t.cpiHandler = u.cpiHandler ∧
    t.sysvars = u.sysvars := by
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
  exact ⟨rfl, rfl, rfl⟩

private theorem untouched {mem : UInt64 → UInt8} {src coin auth : CpiAccountInfo}
    {amount balance supply : UInt64} {skipDelegate : Bool} (x : Ptr)
    (sourceFits : src.dataPtr.toNat + 129 < 2 ^ 64) (mintFits : coin.dataPtr.toNat + 44 < 2 ^ 64)
    (sourceOut : ¬ inSpanNat src.dataPtr 129 x) (mintOut : ¬ inSpanNat coin.dataPtr 44 x) :
    memWriteU64 (memWriteU64 (if skipDelegate then mem else SplTransferAuto.splDelegateMem mem src auth amount)
      (src.dataPtr + 64) balance) (coin.dataPtr + 36) supply x = mem x := by
  have p64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have p72 : (src.dataPtr + 72).toNat = src.dataPtr.toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have p121 : (src.dataPtr + 121).toNat = src.dataPtr.toNat + 121 :=
    u64_add_ofNat_toNat_noWrap (k := 121) (by omega)
  have p36 : (coin.dataPtr + 36).toNat = coin.dataPtr.toNat + 36 :=
    u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  have eight : (8 : UInt64).toNat = 8 := rfl
  unfold inSpanNat at sourceOut mintOut
  rw [memWriteU64_outside _ (coin.dataPtr + 36) x supply (by omega) (by unfold inSpan; omega)]
  rw [memWriteU64_outside _ (src.dataPtr + 64) x balance (by omega) (by unfold inSpan; omega)]
  split
  · rfl
  exact SplTransferAuto.splDelegateMem_frame (by omega) x
    (by unfold inSpan; omega) (by unfold inSpanNat; omega)

/-- Positions and space from the transaction serializer, independent of the token program. -/
private theorem slotSpace {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {i : Fin ms.length}
    (full : b.nonDup i = true) :
    (b.dataPtr i.val).toNat + 129 < 2 ^ 64 := by
  have fit := (b.slot_info full).2.1
  have growth : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  unfold TxSlotBundle.dataPtr
  rw [dataPtr_toNat_of_lt (by omega)]
  omega

private theorem afterBurn (d : Call) (r : Close.Result)
    (n : d.metas.length = count) (apart : d.Distinct)
    (full : ∀ i, (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).nonDup
      (prefixIndex count d.enough i) = true)
    {u mid : SvmState} {call : CpiCallArgs} {base : Chain}
    (signed : CpiInvokeAuto.SignedCpiCallSpec call u mid) (handler : u.cpiHandler = d.cpi)
    (shown : Presents u.mem (call.inv u) splTokenProgId (SplBurn.data r.burn)
      (SplBurn.accounts (d.key escrow) (d.key mint) (d.key authority)) base)
    (pointers : ∀ src coin auth, (call.inv u).infos = [src, coin, auth] →
      src.dataPtr = (canonical d.fits d.pid).dataPtr (prefixIndex count d.enough escrow).val ∧
      coin.dataPtr = (canonical d.fits d.pid).dataPtr (prefixIndex count d.enough mint).val)
    (x : Ptr) (out : ¬ dirtyData (canonical d.fits d.pid) (dirty d) x) : mid.mem x = u.mem x := by
  obtain ⟨src, coin, auth, h⟩ := SplBurn.shown shown
  have op : u.mem (call.inv u).dataPtr ∈ modelledTokenOps := by
    rw [h.op]
    decide
  have accepted := signed.success
  rw [handler, d.policy.token_call shown.program op] at accepted
  obtain ⟨_, writes⟩ := SplBurn.inverted (rest := []) h
    ((List.append_nil (SplBurn.data r.burn)).symm ▸ shown)
    (d.apart_of_distinct n apart (by decide)) (d.apart_of_distinct n apart (by decide)) accepted
  obtain ⟨left, right⟩ := pointers src coin auth h.infos
  have sourceFits : src.dataPtr.toNat + 129 < 2 ^ 64 := by rw [left]; exact slotSpace (full escrow)
  have mintFits : coin.dataPtr.toNat + 44 < 2 ^ 64 := by
    rw [right]
    have := slotSpace (full mint)
    omega
  have growth : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
  have sourceOut : ¬ inSpanNat src.dataPtr 129 x := by
    rw [left]
    intro hit
    apply out
    refine ⟨_, List.mem_cons_self, full escrow, ?_⟩
    unfold inSpanNat at hit ⊢
    omega
  have mintOut : ¬ inSpanNat coin.dataPtr 44 x := by
    rw [right]
    intro hit
    apply out
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, full mint, ?_⟩
    unfold inSpanNat at hit ⊢
    omega
  rw [signed.writeback]
  split
  · rw [writes]
    exact untouched x sourceFits mintFits sourceOut mintOut
  · rfl

theorem tokenFrame (d : Call) (s : Challenge.State) (r : Close.Result)
    (n : d.metas.length = count) (apart : d.Distinct)
    (full : ∀ i, (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).nonDup
      (prefixIndex count d.enough i) = true)
    (active : ∀ i ∈ slotsListN 4 (fun j => prefixIndex count d.enough
      ((Challenge.finish (gate.signer d.inputs) d.c.slot).targets j)),
      metaIsWritable d.metas ((canonical (ix := d.ix) (sg := d.sg) d.fits d.pid).key i) = true) :
    TokenFrame d s r := by
  unfold TokenFrame
  dsimp only
  intro before mid prepared run
  have space := ReachableStack.room d s r before mid prepared run
  obtain ⟨cpi, _, record, clock, start, memory, _⟩ := prepared
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let idx := prefixIndex count d.enough
  let p := trailingCursor b idx count
  let sig := gate.signer d.inputs
  let sign : Option (CallSigner (Fin count)) := some (.checked sig)
  have invoked : invokeBoundExt burnCall.target burnCall.reserve burnCall.ixReserve (p.slot burnCall.progSlot)
      (burnCall.data s d.c.slot r) (burnCall.entries s d.c.slot r) sign p
      burnCall.err before = .ok () mid := run
  have room : STACK_MEM_LO.toNat + burnCall.ixReserve.toNat + (CallSigner.optReserve sign).toNat +
      burnCall.reserve.toNat ≤ before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [start]
    change STACK_MEM_LO.toNat + 16 + 160 + 256 ≤ (STACK_MEM_HI - 184).toNat ∧
      (STACK_MEM_HI - 184).toNat ≤ STACK_MEM_HI.toNat
    decide
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have above : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (prefixIndex count d.enough i).val).toNat + 88 ≤ 2 ^ 64
    omega
  have program := above burnCall.progSlot
  have key : (AccountView.keyPtr (p.slot burnCall.progSlot)).toNat =
      (p.slot burnCall.progSlot).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have keyFar : before.stackSp.toNat ≤ (AccountView.keyPtr (p.slot burnCall.progSlot)).toNat := by omega
  have keyFits : (AccountView.keyPtr (p.slot burnCall.progSlot)).toNat + 32 ≤ 2 ^ 64 := by omega
  have sized := GovernanceBurn.burnSized
  obtain ⟨groups, num, w, u, trace, sent, _, _, _, _, handler, _, aboveStack, _, _, priv, lens, low,
      kept, sys⟩ :=
    invokeBoundExt_spec_signer (signer := sign) sized.ixAligned (sized.ixFits s d.c.slot r)
      sized.aligned (sized.sized s d.c.slot r) room (fun e _ => above e.1) keyFar keyFits invoked
  have wire := trace.wire
  have signed := trace.signed
  obtain ⟨priv', handler', sys'⟩ := caller signed.run
  refine ⟨?_, space, priv'.trans priv, handler'.trans handler, sys'.trans (wire.sysvars.trans sys)⟩
  have tokenKey : d.key token = splTokenProgId := by
    have wanted := CallRecord.program_wanted invoked
    exact ((b.slot_hdr_info_of_unchanged (full token)
      (b.hdr_unchanged_of_inDirtyDataSlots memory (full token))).1.symm.trans wanted :)
  have grants : before.callerSlotPrivileges = b.sPre.callerSlotPrivileges := record.privileges
  have lengths : before.callerSlots = b.sPre.callerSlots := record.dataLens
  have bytes : memReadBytes u.mem (before.stackSp - burnCall.ixReserve)
      (UInt64.ofNat (burnCall.data s d.c.slot r).byteLen).toNat = SplBurn.data r.burn := by
    rw [wire.dataPtr] at sent
    exact sent
  obtain ⟨_, presents, _⟩ := Handler.answered_of_tables (before := before) (done := mid)
    (program := splTokenProgId) (prog := token) (es := (burnCall.entries s d.c.slot r).list)
    d.fits idx (fun _ _ => prefixIndex_injective) count full active tokenKey
    memory lengths (fun a far => kept a (by omega)) (Nat.le_trans low room.2)
    (wire.privileges.symm.trans (priv.trans grants)) (wire.origDataLens.symm.trans (lens.trans lengths))
    (sys.trans clock) wire signed bytes
  intro x outside
  have far : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => outside (.inl h)
  have unmodified : mid.mem x = u.mem x := by
    refine afterBurn d r n apart full signed (handler.trans cpi) presents ?_ x (fun h => outside (.inr h))
    intro src coin auth infos
    have eq := infos.symm.trans wire.infos
    exact ⟨congrArg CpiAccountInfo.dataPtr (List.cons.inj eq).1,
      congrArg CpiAccountInfo.dataPtr (List.cons.inj (List.cons.inj eq).2).1⟩
  refine unmodified.trans ((aboveStack x (Nat.le_trans room.2 far)).trans (memory x ?_))
  rintro (onStack | ⟨i, listed, unique, hit⟩)
  · exact outside (.inl onStack)
  · exact outside (.inr ⟨i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed), unique, hit⟩)

/-- The observed writable targets and distinct metas suffice for the burn frame. -/
theorem observedFrame {d : Call} {s : Challenge.State} {r : Close.Result} (obs : Observed d s r) :
    TokenFrame d s r := by
  obtain ⟨n, apart, _, specs, _⟩ := obs
  have setup : StrictInput.Prefix count d.c d.metas d.sg d.ix d.pid := by
    refine ⟨d.fits, ?_⟩
    rw [List.take_of_length_le (Nat.le_of_eq n)]
    exact apart
  refine tokenFrame d s r n apart (fun i => setup.full _ i.isLt) ?_
  intro i at_
  obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp at_
  match j with
  | 0 => exact (specs _ (.head _)).writable rfl
  | 1 => exact (specs _ (.tail _ (.tail _ (.head _)))).writable rfl
  | 2 => exact (specs _ (.tail _ (.tail _ (.tail _ (.head _))))).writable rfl
  | 3 => exact (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).writable rfl

end Percolator.Conditional.Proofs.ReachableBurn
