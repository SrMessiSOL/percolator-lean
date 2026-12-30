import Percolator.Verify.FutarchyLiveLeg
import Percolator.Verify.FutarchyLivePayment

/-!
# Project the coupled exchange

Use the pool's write and four consecutive calls in their real order.
Neither claim can stand in for a different execution of the dispatcher.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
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



open LiveFlow

private theorem inTargets (idx : Fin Swap.count → Fin ms.length) (market : UInt8) :
    [idx Swap.source, idx (LivePayment.inDst market), idx Swap.pool] ⊆ targets.map idx := by
  intro i h
  have mem : LivePayment.inDst market ∈ targets := by
    have a := LivePayment.listed market Swap.inVault Swap.inPass Swap.inFail
    exact (show [Swap.inVault, Swap.inPass, Swap.inFail] ⊆ targets by decide) a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact List.mem_map_of_mem (by decide : Swap.source ∈ targets)
  · exact List.mem_map_of_mem mem
  · exact List.mem_map_of_mem (by decide : Swap.pool ∈ targets)

private theorem more {a z : List (Fin ms.length)} (inc : a ⊆ z)
    (mem : MemStackOr b.sPre s (LiveFrame.Written b a)) :
    MemStackOr b.sPre s (LiveFrame.Written b z) := by
  intro x clear
  apply mem x
  rintro (sp | ⟨i, seen, full, hit⟩ | ⟨i, seen, hit⟩)
  · exact clear (.inl sp)
  · obtain ⟨j, old, eq⟩ := List.mem_map.mp seen
    exact clear (.inr (.inl ⟨i, List.mem_map.mpr ⟨j, inc old, eq⟩, full, hit⟩))
  · exact clear (.inr (.inr ⟨i, inc seen, hit⟩))

private theorem exchangePay (sig : PdaSigner (Fin Swap.count)) (v : Swap.Payment) (out : UInt64)
    (bounds : AgaveTxBounds c ms sg ix) (count : Swap.count ≤ ms.length)
    (unique : ((ms.take Swap.count).map TxAccMeta.key).Nodup)
    (all : ∀ i : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true)
    (widths : LiveFlow.Checked (canonical bounds pid) (prefixIndex Swap.count count))
    (before : RewardFrame c (commitIx c ms sg s))
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) [prefixIndex Swap.count count Swap.pool]))
    (low : s.stackSp = STACK_MEM_HI - 184)
    (model : Deployed pid Timed.dispatch s.cpiHandler s.linkedCalleeProgs)
    (policy : CpiPolicyNested pid s.cpiHandler)
    (priv : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : s.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : s.sysvars = c.sysvars)
    (run : Swap.pay sig v c.slot out (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid)
      (prefixIndex Swap.count count) Swap.count) s = .ok () t) :
    RewardFrame c (commitIx c ms sg t) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex Swap.count count
  have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have full := fun i => all (idx i)
  unfold Swap.pay at run
  obtain ⟨⟨⟩, paid, first, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, merged, merge, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
  obtain ⟨⟨⟩, split, mint, send⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
  obtain ⟨effect, host, sp, slots, rights, link, time, kept⟩ :=
    LivePayment.input b idx full inj (v := v) (out := out) policy lens memory
      (by rw [low]; decide) (by rw [low]; decide) first
  have phase : Stage b idx paid (1024 + 1080 + 1080) := by
    refine ⟨compose before (LivePayment.frame effect (full _) (full _) (LivePayment.lengths memory)).1,
      more (inTargets idx v.market) kept, ?_, ?_, ?_, ?_, rights.trans priv, slots.trans lens, time.trans clock⟩
    · rw [sp, low]; decide
    · rw [sp, low]; decide
    · rw [host, link]; exact model
    · rw [host]; exact policy
  have a := LiveFlow.one false sig v.mergeable bounds count unique all widths
    (budget := 1024 + 1080) phase merge
  have z := LiveFlow.one true sig (Swap.shortfall v.market out v.available) bounds count unique all widths
    (budget := 1024) a mint
  have hdr (i : Fin Swap.count) : Payment.Header b.sPre split (b.slotPtr (idx i).val) := by
    intro x lo hi either
    exact LiveFrame.clean z.memory all (idx i) x lo (Or.imp_right (fun after => ⟨after, hi⟩) either)
  have final := LivePayment.output b idx full inj (v := v) (out := out) z.policy z.lens
    (fun i _ => hdr i) z.low z.high send
  exact compose z.frame (LivePayment.frame final (full _) (full _)
    (fun i _ => LiveFrame.lengths z.memory all i)).1

theorem projectExchange {host : VerifyCpiHandler} {linked : List (List UInt8)} {d : Chain}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (dep : Deployed pid Timed.dispatch host linked)
    (ran : RanLinked linked host Live.exchange c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Live.exchange = exactly Swap.count (Handler.entryPda
      ((Spot.authorityOf Swap.pool Swap.authority).storedBump Swap.pool Spot.Pool.bumpOff)
      Live.swapHandler Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨st, post, listed, own, same, stack, now, time, _, _, privileges, lens, rent, policy, _, executed, rfl, _⟩ := ran
  obtain ⟨size, inner⟩ := CheckedDispatch.exactly_ok bounds same executed (by decide)
  obtain ⟨count, b, w, is, unique, full, _, _, _, fresh, sp, slot, _, handler, record, run, unix⟩ :=
    Handler.entryPda_checked Live.swapHandler bounds same stack now inner (by decide)
  subst b
  let idx := prefixIndex Swap.count count
  let x := trailingInputs c ms sg ix pid idx Swap.count
  let b := canonical bounds pid
  let sign := ((Spot.authorityOf Swap.pool Swap.authority).storedBump Swap.pool Spot.Pool.bumpOff).signer x
  have safe := Proofs.liveSwapBounds sign c.slot
  obtain ⟨v, new, before, done, _, saw, sat, _, _, _, _, _, only, memory, wrote, stepped, agree, _⟩ :=
    Handler.ran_parsed (Live.swapHandler sign c.slot) safe.2 safe.1 b count full fresh run
  have all : ∀ i : Fin ms.length, b.nonDup i = true := by
    intro i
    let j : Fin Swap.count := ⟨i.val, by rw [← size]; exact i.isLt⟩
    have eq : idx j = i := Fin.ext rfl
    exact eq ▸ full j
  have widths := LiveFlow.checked b count saw sat
  have initial : RewardFrame c (commitIx c ms sg before) := by
    refine rewardFrame (WroteBut.of_agree (passed := []) wrote (fun _ _ => rfl) rfl) ?_ (by intro _ h; cases h)
    intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨acc, found, _⟩ := saw.account (sat _ (List.Mem.head _)) rfl
    refine ⟨acc, found, ?_⟩
    have hidden : ¬ GovernanceWidth (c.acctOrEmpty (x.key Swap.pool)) := (widths Swap.pool (by decide)).2.2
    change c.accts (x.key Swap.pool) = some acc at found
    simpa only [Chain.acctOrEmpty, found] using hidden
  have clock : before.sysvars = c.sysvars := by
    rw [only]
    simp only [SvmState.sysvars, Chain.sysvars, slot, unix, time, record.rent, rent]
  have model : Deployed pid Timed.dispatch before.cpiHandler before.linkedCalleeProgs := by
    rw [only]
    change Deployed pid Timed.dispatch w.cpiHandler w.linkedCalleeProgs
    rw [handler, record.linked, listed, own]
    exact dep
  have allowed : CpiPolicyNested pid before.cpiHandler := by
    rw [only]
    change CpiPolicyNested pid w.cpiHandler
    rw [handler]
    exact policy
  have result := exchangePay sign v.payment new.out bounds count unique all widths initial memory
    (by rw [only]; exact sp) model allowed (by rw [only]; exact record.privileges.trans privileges)
    (by rw [only]; exact record.dataLens.trans lens) clock stepped
  apply projectRewardFrame live
  intro k
  have endEq : (commitIx c ms sg post).acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [agree]
  rw [endEq]
  exact result k

end Percolator.Futarchy.GovernanceBridge
