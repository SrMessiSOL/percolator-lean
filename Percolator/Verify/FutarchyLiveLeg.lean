import Percolator.Verify.FutarchyLiveMeta
import Percolator.Verify.FutarchyLiveSlots
import Percolator.Verify.FutarchyLiveNested
import Percolator.Verify.FutarchyMarketFramesRebase

/-! Compose the real merge and split calls, including zero amounts. -/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.LiveFlow
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Live
open LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerCpiWriteback

set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {s t : SvmState} {b : TxSlotBundle c ms sg ix pid ms.length}
  {dirty : List (Fin ms.length)}



open LeanSVM.Verify.MathSpecs

structure Stage (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Swap.count → Fin ms.length) (s : SvmState) (budget : Nat) : Prop where
  frame : RewardFrame c (commitIx c ms sg s)
  memory : MemStackOr b.sPre s (LiveFrame.Written b (targets.map idx))
  low : STACK_MEM_LO.toNat + budget ≤ s.stackSp.toNat
  high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  deployed : Deployed pid Timed.dispatch s.cpiHandler s.linkedCalleeProgs
  policy : CpiPolicyNested pid s.cpiHandler
  privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges
  lens : s.callerSlots = b.sPre.callerSlots
  clock : s.sysvars = c.sysvars

theorem one (split : Bool) (sig : PdaSigner (Fin Swap.count)) (amount : UInt64)
    (bounds : AgaveTxBounds c ms sg ix) (count : Swap.count ≤ ms.length)
    (unique : ((ms.take Swap.count).map TxAccMeta.key).Nodup)
    (all : ∀ i : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true)
    (widths : Checked (canonical bounds pid) (prefixIndex Swap.count count))
    {budget : Nat}
    (pre : Stage (canonical bounds pid) (prefixIndex Swap.count count) s (budget + 1080))
    (run : (Swap.claim split).toAfterSigned sig () c.slot amount
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid)
        (prefixIndex Swap.count count) Swap.count) s = .ok () t) :
    Stage (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex Swap.count count) t budget := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex Swap.count count
  let x := trailingInputs c ms sg ix pid idx Swap.count
  let spec := Swap.claim split
  let signer := some (CallSigner.checked sig)
  have room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat +
      spec.reserve.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    change STACK_MEM_LO.toNat + 16 + 160 + 904 ≤ s.stackSp.toNat ∧ _
    have := pre.low
    exact ⟨by omega, pre.high⟩
  have write : ∀ i ∈ targets.map idx, metaIsWritable ms (b.key i) = true := by
    intro i h
    obtain ⟨j, mem, rfl⟩ := List.mem_map.mp h
    exact (widths j mem).1
  have called : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor b idx Swap.count).slot spec.progSlot)
      (spec.data () c.slot amount) (spec.entries () c.slot amount) signer
      (trailingCursor b idx Swap.count) spec.err s = .ok () t := run
  obtain ⟨accepted, outside⟩ := selfCallRebased (sized split) rfl (v := ()) (new := amount)
    (slot := c.slot) (signer := signer) (err := spec.err) bounds count unique all write
    pre.memory room pre.privileges pre.lens pre.clock pre.deployed.1 called
  have frame : RewardFrame c (commitIx c ms sg t) := by
    refine writeback pre.deployed pre.frame ?_ accepted outside ?_
    · intro k sign mem
      obtain ⟨e, listed', eq⟩ := List.mem_map.mp mem
      have key : x.key e.1 = k := congrArg Prod.fst eq
      have yes : e.2.1 = true := congrArg (fun p => p.2.1) eq
      rw [← key]
      exact (widths _ (listed split c.slot amount e listed' yes)).2
    · intro a z nested
      exact liveClaimFrame split amount (rest := (IxBytes.u64 amount .nil).toBytes) nested
  obtain ⟨sp, priv, slots, clock, link, host, _⟩ := liveMeta (sized split) (v := ()) (new := amount)
    (slot := c.slot) (pid := pid) (signer := signer) (err := spec.err) bounds count unique room called
  change StackStep s t 1080 at sp
  unfold StackStep at sp
  have low := pre.low
  have high := pre.high
  refine ⟨frame, ?_, by omega, by omega, ?_, ?_, priv.trans pre.privileges,
    slots.trans pre.lens, clock.trans pre.clock⟩
  · have step := (congrFun (Handler.invoke_trailing spec.target spec.reserve spec.ixReserve
      ((slotCursor b idx).slot spec.progSlot) (spec.data () c.slot amount)
      (spec.entries () c.slot amount) signer (slotCursor b idx)
      ⟨b.slotPtr Swap.count, UInt64.ofNat (ms.length - Swap.count)⟩ spec.err) s).symm.trans called
    have fit := sized split
    refine LiveFrame.advance (idx := idx) (program := spec.progSlot) all fit.ixAligned
      (fit.ixFits () c.slot amount) fit.aligned (fit.sized () c.slot amount) room pre.memory step ?_ frame
    intro e h w
    have mem := listed split c.slot amount e h w
    exact ⟨List.mem_map_of_mem mem, (widths _ mem).1⟩
  · rw [host, link]
    exact pre.deployed
  · rw [host]
    exact pre.policy

end Percolator.Futarchy.GovernanceBridge.LiveFlow
