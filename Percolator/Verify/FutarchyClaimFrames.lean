import Percolator.Verify.FutarchyClaimToken
import Percolator.Verify.FutarchyMarketFrames
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.DslLedgerExt
import Percolator.Verify.FutarchyRewardFrames
import Percolator.Futarchy.Proofs.ClaimBounds

/-!
# Claim CPIs and proposal history

Split, merge and redemption execute three calls each. The two outcome
calls are raw MintTo or Burn calls. The other call uses TransferChecked.
Each call is interpreted on its actual intermediate state. Both branches
keep account lengths and leave governance accounts unchanged.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query Percolator.Futarchy.Claims

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord
/-- Recover a single direct call at any point in a sequence from
    its actual intermediate state. This allows declared dirty slots and a
    nonempty call history. No final balance or governance assumption enters. -/
theorem claimRawStepProgram {programId : Pubkey} {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))} {s t : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : s.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : s.sysvars = c.sysvars)
    (program : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = programId)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) err s = .ok () t) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    AfterCall s.cpiHandler programId (spec.data v slot new).toBytes
      ((spec.entries v slot new).list.map fun e => (x.key e.1, e.2))
      (commitIx c ms sg s) (commitIx c ms sg t) := by
  intro x
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have distinct : HandlerContract.StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨mem, inv, mem', shown, accepted, answered, _⟩ :=
    Handler.answered_of_invoke sized (v := v) (new := new) (slot := slot) bounds count unique
      writable memory room privileges lens clock run
  have step := (congrFun (Handler.invoke_trailing spec.target spec.reserve spec.ixReserve
    ((Query.slotCursor b idx).slot spec.progSlot) (spec.data v slot new)
    (spec.entries v slot new) signer (Query.slotCursor b idx)
    ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ err) s).symm.trans run
  change x.key spec.progSlot = programId at program
  rw [← program]
  refine ⟨mem, inv, mem', shown, accepted, ?_, answered⟩
  intro k free
  have outside : ∀ e ∈ (spec.entries v slot new).list, e.2.1 = true → b.key (idx e.1) ≠ k := by
    intro e member w same
    apply free e.2.2
    exact List.mem_map.mpr ⟨e, member, Prod.ext same (Prod.ext w rfl)⟩
  have eq : (commitIx c ms sg t).accts k = (commitIx c ms sg s).accts k := by
    refine commitIx_agree bounds (fun j hj key nd y lo hi => ?_) (fun j hj key nd => ?_)
    · exact slot_kept full sized.ixAligned (sized.ixFits v slot new) sized.aligned
        (sized.sized v slot new) room memory step outside hj key nd bounds y lo hi
    · exact (len_after_writes b memory hj nd).trans (by rw [key])
  unfold Chain.acctOrEmpty
  rw [eq]

/-- A constant-target call supplies the token program identity from the guard. -/
theorem claimRawStep {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec) (fixed : spec.target = .const splTokenProgId)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))} {s t : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : s.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : s.sysvars = c.sysvars)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) err s = .ok () t) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    AfterCall s.cpiHandler splTokenProgId (spec.data v slot new).toBytes
      ((spec.entries v slot new).list.map fun e => (x.key e.1, e.2))
      (commitIx c ms sg s) (commitIx c ms sg t) := by
  intro x
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have distinct : HandlerContract.StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have step := (congrFun (Handler.invoke_trailing spec.target spec.reserve spec.ixReserve
    ((Query.slotCursor b idx).slot spec.progSlot) (spec.data v slot new)
    (spec.entries v slot new) signer (Query.slotCursor b idx)
    ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ err) s).symm.trans run
  have program : x.key spec.progSlot = splTokenProgId := by
    obtain ⟨⟨⟩, _, check, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp step
    have target := ((requireProgTarget_ok_iff ..).mp check).2
    rw [fixed] at target
    exact (b.slot_hdr_info_of_unchanged (full spec.progSlot)
      (b.hdr_unchanged_of_inDirtyDataSlots memory (full spec.progSlot))).1.symm.trans target
  exact claimRawStepProgram sized (v := v) (new := new) (slot := slot) bounds count unique
    writable memory room privileges lens clock program run

/-- All potentially changed slots have fixed, non-governance widths.
    Nested calls reuse this bound when committing the caller's slots. -/
def ClaimWidths (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : Prop :=
  ∃ count : Move.count ≤ ms.length,
    let x := trailingInputs c ms sg ix pid (prefixIndex Move.count count) Move.count
    ∀ i ∈ [Move.record, Move.underlying, Move.escrow, Move.passMint, Move.passTokens,
        Move.failMint, Move.failTokens],
      (c.acctOrEmpty (x.key i)).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        ¬ GovernanceWidth (c.acctOrEmpty (x.key i))

private theorem claimWidthsOfRun {l : UInt64} (op : UInt8) (q : Query (Fin Move.count) l.toNat UInt64)
    (safe : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Safe)
    (bounded : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Bounded)
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        (Move.handler (l := l) op q) Err.invalidArgument) Err.invalidArgument) c ms sg ix pid d calls) :
    ClaimWidths c ms sg ix pid := by
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨count, _, _, b, _, _, saw, _, sat, _⟩ :=
    Handler.ran_pda (Move.handler (l := l) op q) safe bounded bounds inner (by decide)
  let x := trailingInputs c ms sg ix pid (prefixIndex Move.count count) Move.count
  have good {i : Fin Move.count} {spec : AccountSpec (Fin Move.count)} (test : spec.Sat x i)
      (n : UInt64) (width : spec.exactSize = some n) (small : n.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat)
      (apart : n ≠ 88 ∧ n ≠ 144) :
      (c.acctOrEmpty (x.key i)).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        ¬ GovernanceWidth (c.acctOrEmpty (x.key i)) := by
    have observed := test.exactSize n width
    rw [saw.acct i] at observed
    constructor
    · have size := congrArg UInt64.toNat observed
      have fits : (c.acctOrEmpty (x.key i)).data.size < 2 ^ 64 := slot_size_lt b (prefixIndex Move.count count i)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at size
      exact size ▸ small
    · unfold GovernanceWidth
      rw [observed]
      exact not_or.mpr apart
  refine ⟨count, ?_⟩
  intro _ i mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good (sat _ (List.Mem.head _)) 176 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) 165 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) 165 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) 82 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) 165 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) 82 rfl (by decide) (by decide)
  · exact good (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) 165 rfl (by decide) (by decide)

theorem claimSplitSizes (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.split c ms sg ix pid d calls) :
    ClaimWidths c ms sg ix pid := by
  have row : Claims.split = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.split Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact claimWidthsOfRun (l := 9) 3 (Query.arg 1)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).2)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).1) bounds ran

theorem claimMergeSizes (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.merge c ms sg ix pid d calls) :
    ClaimWidths c ms sg ix pid := by
  have row : Claims.merge = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.merge Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact claimWidthsOfRun (l := 9) 4 (Query.arg 1)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).2)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).1) bounds ran

theorem claimRedeemSizes (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.redeem c ms sg ix pid d calls) :
    ClaimWidths c ms sg ix pid := by
  have row : Claims.redeem = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.redeem Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact claimWidthsOfRun (l := 1) 5 (Query.pure 0)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).2)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).1) bounds ran


namespace ClaimToken
open LeanSVM.Verify.MathSpecs

variable {b : TxSlotBundle c ms sg ix pid ms.length} {s t : SvmState}
  {src dst : Fin ms.length}

/-- A transfer can write lamports, but keeps both length words intact. -/
private theorem paymentFrame (effect : Payment.Effect b src dst s t)
    (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    (hdr : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    PairFrame b src dst s t := by
  constructor
  · intro i full
    by_cases a : src = i
    · subst i
      rw [(b.slot_hdr_info_of_unchanged hs (hdr _ hs)).2.2.1, effect.source]
      exact effect.newSource
    by_cases z : dst = i
    · subst i
      rw [(b.slot_hdr_info_of_unchanged hd (hdr _ hd)).2.2.1, effect.dest]
      exact effect.newDest
    exact Payment.untouchedLength effect hs hd full a z
  · intro i nd a z x lo hi
    exact Payment.outside effect hs hd i.isLt (b.hNonDup _ nd)
      (fun h => a (Fin.ext h)) (fun h => z (Fin.ext h)) lo hi

private def Stable (b : TxSlotBundle c ms sg ix pid ms.length) (s : SvmState) : Prop :=
  RewardFrame c (commitIx c ms sg s) ∧
  ∀ i, b.nonDup i = true → s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
    UInt64.ofNat (b.acct i).data.size

private theorem advance (every : AllSlots b) (pre : Stable b s)
    (step : PairFrame b src dst s t) (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    (left : ¬ GovernanceWidth (b.acct src)) (right : ¬ GovernanceWidth (b.acct dst)) :
    Stable b t := by
  have len (i) (nd : b.nonDup i = true) := (step.length i nd).trans (pre.2 i nd)
  refine ⟨?_, len⟩
  intro k
  have changed (i : Fin ms.length) (full : b.nonDup i = true)
      (small : ¬ GovernanceWidth (b.acct i)) (same : k = b.key i) :
      ((commitIx c ms sg t).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
        (GovernanceWidth (c.acctOrEmpty k) → (commitIx c ms sg t).acctOrEmpty k = c.acctOrEmpty k) := by
    subst k
    refine ⟨?_, fun seen => False.elim (small seen)⟩
    cases wr : metaIsWritable ms (b.key i) with
    | false =>
      have same : (commitIx c ms sg t).accts (b.key i) = c.accts (b.key i) := by
        rcases commitIx_accts_cases c ms sg t (b.key i) with kept | ⟨_, _, _, w, _⟩
        · exact kept
        · rw [wr] at w
          cases w
      unfold Chain.acctOrEmpty
      rw [same]
    | true =>
      rw [commit_slot b full wr]
      unfold readChainAcctFromSlot
      rw [len i full, readByteArray_size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b i)]
      rfl
  by_cases first : k = b.key src
  · exact changed _ hs left first
  by_cases second : k = b.key dst
  · exact changed _ hd right second
  have same : (commitIx c ms sg t).accts k = (commitIx c ms sg s).accts k := by
    apply commitIx_agree b.hB
    · intro j hj key nd x lo hi
      let i : Fin ms.length := ⟨j, hj⟩
      have eq : b.key i = k := key
      refine step.outside i (every i nd) (fun h => first (eq.symm.trans (congrArg b.key h.symm)))
        (fun h => second (eq.symm.trans (congrArg b.key h.symm))) x lo ?_
      rw [← key] at hi
      exact hi
    · intro j hj key nd
      rw [← key]
      exact pre.2 ⟨j, hj⟩ (every _ nd)
  have eq : (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [eq]
  exact pre.1 k

private theorem effects
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Move.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) (inj : ∀ i j, idx i = idx j → i = j) (every : AllSlots b)
    (small : ∀ i ∈ [Move.record, Move.underlying, Move.escrow, Move.passMint, Move.passTokens,
      Move.failMint, Move.failTokens], ¬ GovernanceWidth (b.acct (idx i)))
    {s t : SvmState} {v : Balances} {new : Plan} {sig : PdaSigner (Fin Move.count)}
    {l : UInt64} {op : UInt8} {q : Query (Fin Move.count) l.toNat UInt64}
    (frame : RewardFrame c (commitIx c ms sg s))
    (memory : MemStackOr b.sPre s (dirtyData b (slotsListN 1 fun _ => idx Move.record)))
    (low : s.stackSp = STACK_MEM_HI - 184) (policy : CpiPolicyNested pid s.cpiHandler)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (run : (Move.handler (l := l) op q sig c.slot).after v c.slot new
      (Query.trailingCursor b idx Move.count) s = .ok () t) :
    RewardFrame c (commitIx c ms sg t) := by
  have hdr (i) (nd : b.nonDup i = true) := b.hdr_unchanged_of_inDirtyDataSlots memory nd
  have start : Stable b s := ⟨frame, fun i nd => (b.slot_hdr_info_of_unchanged nd (hdr i nd)).2.2.1⟩
  have ne {i j : Fin Move.count} (diff : i ≠ j) : idx i ≠ idx j := fun h => diff (inj i j h)
  have room : STACK_MEM_LO.toNat + 2048 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    decide
  simp only [Move.handler, beq_iff_eq] at run
  split at run
  · obtain ⟨⟨⟩, u, paid, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, first, second⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
    obtain ⟨payment, handler, rest⟩ := Payment.perform Move.deposit rfl idx full (ne (by decide)) policy lens
      (fun i _ => hdr _ (full i)) (by rw [low]; decide) (by rw [low]; decide) (v := v) (u := new) paid
    obtain ⟨sp, slots⟩ := rest Move.user rfl
    rw [low] at sp
    have later : STACK_MEM_LO.toNat + 1024 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [sp]
      decide
    have kept (i : Fin Move.count) (a : Move.underlying ≠ i) (z : Move.escrow ≠ i) :=
      Payment.headers payment (full _) (full _) (full i) (ne a) (ne z) (hdr _ (full i))
    have yes := raw idx full every Move.passMint Move.passTokens Move.authority 7 new.pass
      (.inl rfl) (some (.checked sig)) (by change 160 ≤ 160; decide) (by
        intro i member
        apply kept
        · revert member; revert i; decide
        · revert member; revert i; decide) (by rw [handler]; exact policy) (slots.trans lens)
      (by omega) later.2 first
    have used := yes.stack
    unfold StackStep at used
    have no := raw idx full every Move.failMint Move.failTokens Move.authority 7 new.fail
      (.inl rfl) (some (.checked sig)) (by change 160 ≤ 160; decide) (by
        intro i member
        apply yes.keep (full i)
        apply kept
        · revert member; revert i; decide
        · revert member; revert i; decide) (by rw [yes.handler, handler]; exact policy)
      (yes.lens.trans (slots.trans lens)) (by omega) (by omega) second
    have a := advance every start (paymentFrame payment (full _) (full _) hdr)
      (full _) (full _) (small Move.underlying (by decide)) (small Move.escrow (by decide))
    have z := advance every a yes.frame (full _) (full _)
      (small Move.passMint (by decide)) (small Move.passTokens (by decide))
    exact (advance every z no.frame (full _) (full _)
      (small Move.failMint (by decide)) (small Move.failTokens (by decide))).1
  · obtain ⟨⟨⟩, u, first, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, second, paid⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
    have yes := raw idx full every Move.passTokens Move.passMint Move.user 8 new.pass (.inr rfl)
      none (by decide) (fun i _ => hdr _ (full i)) policy lens (by omega) room.2 first
    have used := yes.stack
    unfold StackStep at used
    have no := raw idx full every Move.failTokens Move.failMint Move.user 8 new.fail (.inr rfl)
      none (by decide) (fun i _ => yes.keep (full i) (hdr _ (full i)))
      (by rw [yes.handler]; exact policy) (yes.lens.trans lens) (by omega) (by omega) second
    have spent := no.stack
    unfold StackStep at spent
    have endHdr (i) (nd : b.nonDup i = true) := no.keep nd (yes.keep nd (hdr i nd))
    have bound : Move.withdraw.auth.minStack ≤ STACK_MEM_LO.toNat + 1024 := by decide
    obtain ⟨payment, _⟩ := Payment.perform Move.withdraw rfl idx full (ne (by decide))
      (by rw [no.handler, yes.handler]; exact policy) (no.lens.trans (yes.lens.trans lens))
      (fun i _ => endHdr _ (full i)) (by omega) (by omega) (v := v) (u := new) paid
    have a := advance every start yes.frame (full _) (full _)
      (small Move.passTokens (by decide)) (small Move.passMint (by decide))
    have z := advance every a no.frame (full _) (full _)
      (small Move.failTokens (by decide)) (small Move.failMint (by decide))
    exact (advance every z (paymentFrame payment (full _) (full _) endHdr) (full _) (full _)
      (small Move.escrow (by decide)) (small Move.underlying (by decide))).1

end ClaimToken

private theorem projectClaim {l : UInt64} (op : UInt8) (q : Query (Fin Move.count) l.toNat UInt64)
    (safe : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Safe)
    (bounded : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Bounded)
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        (Move.handler (l := l) op q) Err.invalidArgument) Err.invalidArgument) c ms sg ix pid d calls) :
    RewardFrame c d := by
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨count, v, new, b, before, done, saw, _, sat, _, _, _, at_, memory, low, _, _, _, policy,
    _, _, _, lens, slots, wrote, after, agree, _, _, _⟩ :=
    Handler.ran_pda (Move.handler (l := l) op q) safe bounded bounds inner (by decide)
  let idx := prefixIndex Move.count count
  have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have initial : RewardFrame c (commitIx c ms sg before) := by
    refine rewardFrame (WroteBut.of_agree (passed := []) wrote (fun _ _ => rfl) rfl) ?_ (by intro _ h; cases h)
    intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact rewardRecordFrame saw (sat _ (List.Mem.head _)) rfl (size := 176) rfl (by decide)
  obtain ⟨_, widths⟩ := claimWidthsOfRun (l := l) op q safe bounded bounds ran
  have complete := ClaimToken.effects b idx (fun i => (at_ i).1) inj (fun j nd => (slots j nd).1)
    (fun i hi => (widths i hi).2) (l := l) (op := op) (q := q)
    (v := v) (new := new) initial memory low policy lens after
  intro k
  have same : d.acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [agree]
  rw [same]
  exact complete k

theorem claimSplitFrame (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.split c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.split = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.split Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 9) 3 (Query.arg 1)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).2)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).1) bounds ran

theorem claimMergeFrame (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.merge c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.merge = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.merge Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 9) 4 (Query.arg 1)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).2)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).1) bounds ran

theorem claimRedeemFrame (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Claims.redeem c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.redeem = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.redeem Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 1) 5 (Query.pure 0)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).2)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).1) bounds ran

theorem projectClaimSplit (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Claims.split c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimSplitFrame bounds ran)

theorem projectClaimMerge (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Claims.merge c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimMergeFrame bounds ran)

theorem projectClaimRedeem (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Claims.redeem c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimRedeemFrame bounds ran)

end Percolator.Futarchy.GovernanceBridge
