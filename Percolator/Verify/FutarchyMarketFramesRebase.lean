import Percolator.Verify.FutarchyMarketFramesReadback
import Percolator.Verify.FutarchyMarketFramesRedeem

set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.HandlerCpiWriteback

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey}

/-- A call after payments has the same semantics as a call immediately
    after the handler's writes. Its actual owner and lamport fields are
    recovered from the slot table, without any restriction on their values. -/
theorem selfCallRebased {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec) (fixed : spec.target = .program)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (full : ∀ i : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))} {s t : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (fun x => dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty x ∨ ∃ i ∈ dirty,
        inSpan (AccountView.ownerPtr ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val)) 40 x))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : s.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : s.sysvars = c.sysvars)
    (listed : pubkeyToBytes pid ∈ s.linkedCalleeProgs)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) err s = .ok () t) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let accounts := (spec.entries v slot new).list.map fun e => (x.key e.1, e.2)
    AcceptedAll s.cpiHandler pid (spec.data v slot new).toBytes accounts pid []
      (commitIx c ms sg s) (commitIx c ms sg t) ∧
      ∀ k, (∀ signer, (k, true, signer) ∉ accounts) →
        (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k := by
  intro x accounts
  let b := canonical bounds pid
  let keys := dirty.map b.key
  let state := commitIx c ms sg s
  let valid := Readback.bounds bounds state keys
  let b' := canonical valid pid
  have keysWrite : ∀ k ∈ keys, metaIsWritable ms k = true := by
    intro k h
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp h
    exact writable i member
  have rebased : MemStackOr b'.sPre s (dirtyData b' dirty) :=
    Readback.memory bounds pid full writable memory
  have both := Readback.tables c state keys ms sg ix pid
  have right : s.callerSlotPrivileges = b'.sPre.callerSlotPrivileges := privileges.trans both.1.symm
  have slots : s.callerSlots = b'.sPre.callerSlots := lens.trans both.2.symm
  have current : s.sysvars = (Readback.read c state keys).sysvars := clock
  rw [← Readback.cursor bounds state keys pid (prefixIndex n count)] at run
  have proof := selfCall (pid := pid) (dirty := dirty) sized fixed (v := v) (new := new) (slot := slot)
    valid count unique writable rebased room right slots current listed run
  dsimp only at proof
  rw [Readback.committed c state ms sg keys keysWrite s,
      Readback.committed c state ms sg keys keysWrite t] at proof
  exact proof

end Percolator.Futarchy.GovernanceBridge
