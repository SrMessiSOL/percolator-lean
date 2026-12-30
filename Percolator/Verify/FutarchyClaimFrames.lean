import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.MintToMinted
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.DslLedgerExt
import Percolator.Verify.FutarchyRewardFrames
import Percolator.Futarchy.Proofs.ClaimBounds

/-!
# Claim CPIs and proposal history

Split, merge and redemption execute three calls each. The two outcome
calls are raw MintTo or Burn calls. The other call uses TransferChecked.
The lemmas below separate the raw call linkage from the token semantics.
The linkage still has to be discharged on actual intermediate states.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query Percolator.Futarchy.Claims

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {c d e : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid mint wallet auth : Pubkey} {calls : List CpiCall} {amount : UInt64}
  {cpi : VerifyCpiHandler}

private theorem joinFrames (one : RewardFrame c d) (two : RewardFrame d e) :
    RewardFrame c e := by
  intro k
  refine ⟨(two k).1.trans (one k).1, fun w => ?_⟩
  have a := (one k).2 w
  exact ((two k).2 (a.symm ▸ w)).trans a

private theorem tokenPair (mintLen : (c.acctOrEmpty mint).data.size = 82)
    (walletLen : (c.acctOrEmpty wallet).data.size = 165)
    (mintNow : (d.acctOrEmpty mint).data.size = (c.acctOrEmpty mint).data.size)
    (walletNow : (d.acctOrEmpty wallet).data.size = (c.acctOrEmpty wallet).data.size)
    (rest : ∀ k, k ≠ mint → k ≠ wallet → d.acctOrEmpty k = c.acctOrEmpty k) :
    RewardFrame c d := by
  intro k
  by_cases m : k = mint
  · subst k
    refine ⟨mintNow, fun h => False.elim ?_⟩
    unfold GovernanceWidth at h
    rw [mintLen] at h
    exact absurd h (by decide)
  by_cases w : k = wallet
  · subst k
    refine ⟨walletNow, fun h => False.elim ?_⟩
    unfold GovernanceWidth at h
    rw [walletLen] at h
    exact absurd h (by decide)
  rw [rest k m w]
  exact ⟨rfl, fun _ => rfl⟩

/-- Even when the caller's CPI handler admits nested calls, classic
    MintTo has the modelled token semantics. -/
theorem claimMintFrame (policy : CpiPolicyNested pid cpi)
    (apart : [mint, wallet, auth].Nodup)
    (made : AfterCall cpi splTokenProgId (SplMintTo.data amount)
      (SplMintTo.accounts mint wallet auth) c d) : RewardFrame c d := by
  obtain ⟨mem, inv, mem', shown, accepted, others, answered⟩ := made
  have model : ModelledInstruction splTokenProgId (SplMintTo.data amount) :=
    .inr ⟨rfl, 7, by decide, rfl⟩
  rw [policy.1 mem inv (model.isModelledCall shown)] at accepted
  have got := SplMintTo.minted_of_answered shown apart accepted answered
  refine tokenPair got.mintAccount.2 got.destination.2.1 got.mintBytes.2.1 got.destinationBytes.2.1 ?_
  intro k m w
  apply others
  intro sign
  simp [SplMintTo.accounts, m, w]

/-- The burn can affect the delegate allowance. The lengths of the
    mint and token account remain fixed. -/
theorem claimBurnFrame (policy : CpiPolicyNested pid cpi)
    (different : wallet ≠ mint) (other : mint ≠ auth)
    (made : AfterCall cpi splTokenProgId (SplBurn.data amount)
      (SplBurn.accounts wallet mint auth) c d) : RewardFrame c d := by
  obtain ⟨mem, inv, mem', shown, accepted, others, answered⟩ := made
  have model : ModelledInstruction splTokenProgId (SplBurn.data amount) :=
    .inr ⟨rfl, 8, by decide, rfl⟩
  rw [policy.1 mem inv (model.isModelledCall shown)] at accepted
  have got := SplBurn.burned shown different other accepted answered
  refine tokenPair got.mintAccount.2 got.source.2.1 got.mintBytes.2.1 got.sourceBytes.2.1 ?_
  intro k m w
  apply others
  intro sign
  simp [SplBurn.accounts, m, w]

private theorem payFrame (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Move.count → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    (spl : SplTransferCall (Fin Move.count) Balances Plan) (classic : spl.programs = .classic)
    {dirty : List (Fin ms.length)} {s t : SvmState} {v : Balances} {new : Plan}
    (previous : RewardFrame c (commitIx c ms sg s))
    (policy : CpiPolicyNested pid s.cpiHandler) (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (low : spl.auth.minStack ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (caller : s.callerProgramId = pubkeyToBytes pid) (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (src : idx spl.src ∉ dirty) (dst : idx spl.dst ∉ dirty) (different : idx spl.src ≠ idx spl.dst)
    (run : spl.run v new (Query.slotCursor b idx) s = .ok () t) :
    RewardFrame c (commitIx c ms sg t) := by
  obtain ⟨allowed, result⟩ := spl.transferred b idx full policy memory low high caller privileges lens
    src dst different run (final := t) (fun _ _ => rfl)
  rw [classic] at allowed
  have tok : b.key (idx spl.tokProg) = splTokenProgId := by
    change (b.key (idx spl.tokProg) == splTokenProgId) = true at allowed
    exact eq_of_beq allowed
  obtain ⟨_, moved, other⟩ := result tok
  intro k
  by_cases from_ : k = b.key (idx spl.src)
  · subst k
    refine ⟨moved.sourceBytes.2.1, fun h => False.elim ?_⟩
    unfold GovernanceWidth at h
    rw [moved.source.2.1] at h
    exact absurd h (by decide)
  by_cases to_ : k = b.key (idx spl.dst)
  · subst k
    refine ⟨moved.destinationBytes.2.1, fun h => False.elim ?_⟩
    unfold GovernanceWidth at h
    rw [moved.destination.2.1] at h
    exact absurd h (by decide)
  have equal : (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [other k from_ to_]
  rw [equal]
  exact previous k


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

/-- Intermediate memory and host requirements for an unsigned burn.
    The frame may include data slots written by an earlier burn. -/
def BurnInput (b : TxSlotBundle c ms sg ix pid ms.length) (s : SvmState) : Prop :=
  ∃ dirty, MemStackOr b.sPre s (dirtyData b dirty) ∧
    (∀ i ∈ dirty, metaIsWritable ms (b.key i) = true) ∧
    STACK_MEM_LO.toNat + 16 + 256 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧ s.callerSlots = b.sPre.callerSlots ∧
    s.sysvars = c.sysvars

private theorem callSized (m w : Fin Move.count) (amount : Plan → UInt64) :
    Handler.WellSized (Move.claimCall false m w amount) := by
  refine ⟨?_, fun _ _ _ => ?_, ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  · change (((16 : UInt64) + 7) &&& 0xfffffffffffffff8) = 16
    decide
  · change 9 ≤ (16 : Nat)
    decide
  · change (((256 : UInt64) + 7) &&& 0xfffffffffffffff8) = 256
    decide
  · change 40 + 72 * 3 ≤ (256 : Nat)
    decide
  · change STACK_MEM_LO.toNat + 16 + 0 + 256 ≤ (STACK_MEM_HI - 40).toNat
    decide

/-- A successful raw Burn execution at either position entails the
    ledger-level token response. No isolated-call assumption is used. -/
theorem claimBurnStep (b : TxSlotBundle c ms sg ix pid ms.length)
    (count : Move.count ≤ ms.length) (unique : ((ms.take Move.count).map TxAccMeta.key).Nodup)
    (m w : Fin Move.count) (qty : Plan → UInt64) {s t : SvmState} {v : Balances} {new : Plan}
    (ready : BurnInput b s)
    (run : (Move.claimCall false m w qty).toAfter v c.slot new
      (Query.trailingCursor b (prefixIndex Move.count count) Move.count) s = .ok () t) :
    let key := fun i => b.key (prefixIndex Move.count count i)
    AfterCall s.cpiHandler splTokenProgId (SplBurn.data (qty new))
      (SplBurn.accounts (key w) (key m) (key Move.user)) (commitIx c ms sg s) (commitIx c ms sg t) := by
  obtain ⟨dirty, memory, writable, low, high, privs, lens, clock⟩ := ready
  let S : TxSlotBundle c ms sg ix pid ms.length := canonical b.hB pid
  have marked : MemStackOr S.sPre s (dirtyData S dirty) :=
    memory.weaken fun x ⟨i, member, nd, hit⟩ => ⟨i, member, by
      simp only [S, canonical, b.hNonDup i nd, Bool.not_false], hit⟩
  exact claimRawStep (callSized m w qty) rfl (v := v) (new := new) (slot := c.slot)
    (signer := none) (err := Err.incorrectProgramId) (pid := pid) b.hB count unique
    (dirty := dirty) writable marked ⟨low, high⟩ privs lens clock run

/-- Raw-call obligations for an actual three-call handler. The split's
    first transfer and the withdrawals after both burns are interpreted
    from the run by `payFrame`. The pending evidence is linkage for the
    two mints and the intermediate memory and host facts after each burn. -/
def ClaimLinks (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : Prop :=
  ∀ (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Move.count → Fin ms.length),
    (∀ i, b.nonDup (idx i) = true) → (∀ i j, idx i = idx j → i = j) →
    (∃ count : Move.count ≤ ms.length, idx = prefixIndex Move.count count) →
    ((ms.take Move.count).map TxAccMeta.key).Nodup →
    metaIsWritable ms (b.key (idx Move.record)) = true →
    ∀ (s : SvmState) (v : Balances) (new : Plan),
    MemStackOr b.sPre s (dirtyData b (slotsListN 1 fun _ => idx Move.record)) →
    s.stackSp = STACK_MEM_HI - 184 → CpiPolicyNested pid s.cpiHandler →
    PinnedUnlinked s.linkedCalleeProgs → s.callerProgramId = pubkeyToBytes pid →
    s.callerSlotPrivileges = b.sPre.callerSlotPrivileges → s.callerSlots = b.sPre.callerSlots →
    s.sysvars = c.sysvars →
    let p := Query.trailingCursor b idx Move.count
    let key := fun i => b.key (idx i)
    let atState := fun u => commitIx c ms sg u
    (∀ (sig : PdaSigner (Fin Move.count)) (u w t : SvmState),
        Move.deposit.run v new p s = .ok () u →
        (Move.claimCall true Move.passMint Move.passTokens Plan.pass).toAfterSigned sig v c.slot new p u = .ok () w →
        (Move.claimCall true Move.failMint Move.failTokens Plan.fail).toAfterSigned sig v c.slot new p w = .ok () t →
        AfterCall s.cpiHandler splTokenProgId (SplMintTo.data new.pass)
          (SplMintTo.accounts (key Move.passMint) (key Move.passTokens) (key Move.authority))
          (atState u) (atState w) ∧
        AfterCall s.cpiHandler splTokenProgId (SplMintTo.data new.fail)
          (SplMintTo.accounts (key Move.failMint) (key Move.failTokens) (key Move.authority))
          (atState w) (atState t)) ∧
    (∀ (u w : SvmState),
        (Move.claimCall false Move.passMint Move.passTokens Plan.pass).toAfter v c.slot new p s = .ok () u →
        (Move.claimCall false Move.failMint Move.failTokens Plan.fail).toAfter v c.slot new p u = .ok () w →
        BurnInput b u ∧ u.cpiHandler = s.cpiHandler ∧
        ∃ dirty, MemStackOr b.sPre w (dirtyData b dirty) ∧
          idx Move.escrow ∉ dirty ∧ idx Move.underlying ∉ dirty ∧
          Move.withdraw.auth.minStack ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
          w.cpiHandler = s.cpiHandler ∧ w.callerProgramId = s.callerProgramId ∧
          w.callerSlotPrivileges = s.callerSlotPrivileges ∧ w.callerSlots = s.callerSlots)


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

private theorem linkedEffects (links : ClaimLinks c ms sg ix pid)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Move.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) (inj : ∀ i j, idx i = idx j → i = j)
    (count : Move.count ≤ ms.length) (indices : idx = prefixIndex Move.count count)
    (unique : ((ms.take Move.count).map TxAccMeta.key).Nodup)
    (record : metaIsWritable ms (b.key (idx Move.record)) = true)
    {s t : SvmState} {v : Balances} {new : Plan} {sig : PdaSigner (Fin Move.count)}
    {l : UInt64} {op : UInt8} {q : Query (Fin Move.count) l.toNat UInt64}
    (frame : RewardFrame c (commitIx c ms sg s))
    (memory : MemStackOr b.sPre s (dirtyData b (slotsListN 1 fun _ => idx Move.record)))
    (low : s.stackSp = STACK_MEM_HI - 184) (policy : CpiPolicyNested pid s.cpiHandler)
    (unlinked : PinnedUnlinked s.linkedCalleeProgs) (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlots = b.sPre.callerSlots) (sys : s.sysvars = c.sysvars)
    (run : (Move.handler (l := l) op q sig c.slot).after v c.slot new
      (Query.trailingCursor b idx Move.count) s = .ok () t) :
    RewardFrame c (commitIx c ms sg t) := by
  obtain ⟨mints, burns⟩ := links b idx full inj ⟨count, indices⟩ unique record s v new memory low policy unlinked
    caller privileges lens sys
  have apart (i j : Fin Move.count) (diff : i ≠ j) : idx i ≠ idx j := fun h => diff (inj i j h)
  have distinct (i j : Fin Move.count) (diff : i ≠ j) : b.key (idx i) ≠ b.key (idx j) :=
    txAccSpecs_nonDup_key_ne c ms sg (idx i).isLt (idx j).isLt (fun h => apart i j diff (Fin.ext h))
      (b.hNonDup _ (full i)) (b.hNonDup _ (full j))
  simp only [Move.handler, beq_iff_eq] at run
  split at run
  · obtain ⟨⟨⟩, u, paid, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, first, second⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
    obtain ⟨yes, no⟩ := mints sig u w t paid first second
    have clean (i : Fin Move.count) (ne : Move.record ≠ i) :
        idx i ∉ slotsListN 1 (fun _ => idx Move.record) := fun h => by
      obtain ⟨_, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp h
      exact ne (inj _ _ same)
    have paidFrame := payFrame b idx full Move.deposit rfl frame policy memory
      (by rw [low]; decide) (by rw [low]; decide) caller privileges lens
      (clean Move.underlying (by decide)) (clean Move.escrow (by decide))
      (apart Move.underlying Move.escrow (by decide)) (v := v) (new := new) paid
    have triple (i j : Fin Move.count) (ij : i ≠ j) (ia : i ≠ Move.authority) (ja : j ≠ Move.authority) :
        [b.key (idx i), b.key (idx j), b.key (idx Move.authority)].Nodup := by
      simp [distinct i j ij, distinct i Move.authority ia, distinct j Move.authority ja]
    exact joinFrames (joinFrames paidFrame
      (claimMintFrame policy (triple Move.passMint Move.passTokens (by decide) (by decide) (by decide)) yes))
      (claimMintFrame policy (triple Move.failMint Move.failTokens (by decide) (by decide) (by decide)) no)
  · obtain ⟨⟨⟩, u, first, tail⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, second, pay⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail
    obtain ⟨next, sameCpi, _, mem, src, dst, lo, hi, handler, from_, privs, slots⟩ := burns u w first second
    have ready : BurnInput b s := by
      refine ⟨_, memory, ?_, by rw [low]; decide, by rw [low]; decide, privileges, lens, sys⟩
      intro i member
      obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
      exact record
    rw [indices] at first second
    have yes := claimBurnStep b count unique Move.passMint Move.passTokens Plan.pass
      (v := v) (new := new) ready first
    have no := claimBurnStep b count unique Move.failMint Move.failTokens Plan.fail
      (v := v) (new := new) next second
    simp only [← indices, sameCpi] at yes no
    have one := claimBurnFrame policy (distinct Move.passTokens Move.passMint (by decide))
      (distinct Move.passMint Move.user (by decide)) yes
    have two := claimBurnFrame policy (distinct Move.failTokens Move.failMint (by decide))
      (distinct Move.failMint Move.user (by decide)) no
    exact payFrame b idx full Move.withdraw rfl (joinFrames (joinFrames frame one) two) (handler.symm ▸ policy)
      mem lo hi (from_.trans caller) (privs.trans privileges) (slots.trans lens) src dst
      (apart Move.escrow Move.underlying (by decide)) (v := v) (new := new) pay

private theorem projectClaim {l : UInt64} (op : UInt8) (q : Query (Fin Move.count) l.toNat UInt64)
    (safe : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Safe)
    (bounded : ∀ sig, (Move.handler (l := l) op q sig c.slot).toUpdateN.Bounded)
    (bounds : AgaveTxBounds c ms sg ix) (links : ClaimLinks c ms sg ix pid)
    (ran : RanCalling (exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        (Move.handler (l := l) op q) Err.invalidArgument) Err.invalidArgument) c ms sg ix pid d calls) :
    RewardFrame c d := by
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  have unique : ((ms.take Move.count).map TxAccMeta.key).Nodup := by
    obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _⟩ := inner
    exact (HandlerContract.StrictInput.Prefix.of_ok Err.invalidArgument bounds same
      (by decide : Move.count < 2 ^ 64) run).2.unique
  obtain ⟨count, v, new, b, before, done, saw, _, sat, _, _, _, at_, memory, low, _, _, _, policy,
    unlinked, caller, privileges, lens, _, wrote, after, agree, _, _, sys⟩ :=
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
  have writable : metaIsWritable ms (b.key (idx Move.record)) = true := by
    change metaIsWritable ms (b.key (prefixIndex Move.count count Move.record)) = true
    rw [(at_ Move.record).2]
    exact saw.passedWritable (sat _ (List.Mem.head _)) rfl
  have complete := linkedEffects links b idx (fun i => (at_ i).1) inj count rfl unique writable
    (l := l) (op := op) (q := q)
    (v := v) (new := new) initial memory low policy unlinked caller privileges lens sys after
  intro k
  have same : d.acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [agree]
  rw [same]
  exact complete k

theorem claimSplitFrame (bounds : AgaveTxBounds c ms sg ix)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.split c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.split = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.split Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 9) 3 (Query.arg 1)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).2)
    (fun sig => (Proofs.claimSplitBounds sig c.slot).1) bounds links ran

theorem claimMergeFrame (bounds : AgaveTxBounds c ms sg ix)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.merge c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.merge = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.merge Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 9) 4 (Query.arg 1)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).2)
    (fun sig => (Proofs.claimMergeBounds sig c.slot).1) bounds links ran

theorem claimRedeemFrame (bounds : AgaveTxBounds c ms sg ix)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.redeem c ms sg ix pid d calls) :
    RewardFrame c d := by
  have row : Claims.redeem = exactly Move.count
      (Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
        Move.redeem Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  exact projectClaim (l := 1) 5 (Query.pure 0)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).2)
    (fun sig => (Proofs.claimRedeemBounds sig c.slot).1) bounds links ran

theorem projectClaimSplit (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.split c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimSplitFrame bounds links ran)

theorem projectClaimMerge (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.merge c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimMergeFrame bounds links ran)

theorem projectClaimRedeem (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (links : ClaimLinks c ms sg ix pid) (ran : RanCalling Claims.redeem c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d :=
  projectRewardFrame live (claimRedeemFrame bounds links ran)

end Percolator.Futarchy.GovernanceBridge
