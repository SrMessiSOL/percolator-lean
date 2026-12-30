import LeanSVM.Verify.DslCreateRecordSlots
import Percolator.Verify.FutarchyClaimFrames
import Percolator.Verify.FutarchyDeployed
import Percolator.Futarchy.Proofs.LP

/-!
# Self-calls and LP redemption

The outer handler must actually invoke the same program. The runtime
link to the deployed dispatcher identifies the nested instruction. Its
account sizes and ledger frame justify the writeback for every writable
account, including the SPL accounts owned by another program.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerCpiWriteback
open Percolator.Futarchy.LP

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall} {host : VerifyCpiHandler} {linked : List (List UInt8)}

/-- Read a signed call's program from the guard, and recover its complete
    writeback and the frame for all accounts outside it. -/
theorem selfCall {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec) (fixed : spec.target = .program)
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
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have distinct : HandlerContract.StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have step := (congrFun (Handler.invoke_trailing spec.target spec.reserve spec.ixReserve
    ((Query.slotCursor b idx).slot spec.progSlot) (spec.data v slot new)
    (spec.entries v slot new) signer (Query.slotCursor b idx)
    ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ err) s).symm.trans run
  have program : x.key spec.progSlot = pid := by
    obtain ⟨⟨⟩, _, check, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp step
    have target := ((requireProgTarget_ok_iff ..).mp check).2
    rw [fixed] at target
    refine ((b.slot_hdr_info_of_unchanged (full spec.progSlot)
      (b.hdr_unchanged_of_inDirtyDataSlots memory (full spec.progSlot))).1.symm.trans target).trans ?_
    change readPubkey s b.progIdPtr = pid
    have hPid := b.disj_progId (full spec.progSlot)
    have low := (b.slot_info (full spec.progSlot)).1
    have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun y hy => ?_).trans b.lift_progId
    unfold inSpan at hy
    exact memory y fun h => h.elim (fun h' => by omega) (DslCreateRecord.program_kept b (by omega))
  obtain ⟨_, _, _, _, _, outside, _⟩ := claimRawStepProgram sized (v := v) (new := new)
    (slot := slot) bounds count unique writable memory room privileges lens clock program run
  obtain ⟨mem, inv, mem', shown, accepted, _, _, back, _⟩ :=
    Handler.answered_of_invoke sized (v := v) (new := new) (slot := slot) bounds count unique
      writable memory room privileges lens clock run
  have unchanged : Wrote (commitIx c ms sg s) (commitIx c ms sg s) pid [] :=
    ⟨(by intro _ h; cases h), (by intro _ h; cases h), fun _ _ h _ => h, fun _ _ => rfl, rfl, rfl⟩
  change (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = pid at program
  rw [program] at shown back
  exact ⟨⟨_, mem, inv, mem', unchanged, shown, accepted, back listed⟩, outside⟩

theorem projectSelfCall {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)}
    (dep : Deployed pid Timed.dispatch host linked)
    (accepted : AcceptedAll host pid data accounts pid [] c d)
    (outside : ∀ k, (∀ signer, (k, true, signer) ∉ accounts) → d.acctOrEmpty k = c.acctOrEmpty k)
    (live : Funded pid c)
    (effect : ∀ a z, CalleeRan pid Timed.dispatch data accounts a z → RewardFrame a z ∧
      ∀ k signer, (k, true, signer) ∈ accounts → (a.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨c₁, a, z, wrote, same, _, nested, holds⟩ := accepted.ran dep
  obtain ⟨frame, small⟩ := effect _ _ nested
  apply preserveProjection
  intro k seen
  by_cases member : ∃ signer, (k, true, signer) ∈ accounts
  · obtain ⟨signer, passed⟩ := member
    have untouched := wrote.others k (by simp)
    have start := same (k, true, signer) passed
    rw [untouched] at start
    have sizes : (a.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
      have := congrArg (fun a => a.data.length) start
      simpa [CpiAccountSnapshot.of] using this
    have held := holds k signer passed (by rw [untouched, (frame k).1, sizes])
      (by rw [untouched, ← sizes]; exact small k signer passed)
    have finalSize : (d.acctOrEmpty k).data.size = (a.acctOrEmpty k).data.size := by
      have := congrArg (fun a => a.data.length) held
      simp only [CpiAccountSnapshot.of, Array.length_toList] at this
      exact this.trans (frame k).1
    have width : GovernanceWidth (a.acctOrEmpty k) := by
      unfold GovernanceWidth
      rcases seen with old | later
      · rw [sizes]
        rcases old.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide
      · rw [← finalSize]
        rcases later.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide
    rw [(frame k).2 width] at held
    have eq := held.trans start
    have lamports := congrArg (·.lamports) eq
    have owner := congrArg (·.owner) eq
    have bytes := congrArg (·.data) eq
    simp only [CpiAccountSnapshot.of] at lamports owner bytes
    have own := pubkeyToBytes_injective owner
    have dataEq := ByteArray.ext (Array.toList_inj.mp bytes)
    unfold Visible at seen
    rw [own, dataEq] at seen
    have funded := live k (seen.elim id id)
    exact ⟨funded, lamports ▸ funded, own, dataEq⟩
  · have untouched := outside k (fun signer h => member ⟨signer, h⟩)
    rw [untouched] at seen ⊢
    have funded := live k (seen.elim id id)
    exact ⟨funded, funded, rfl, rfl⟩

/-- The account layout shared by both LP redemptions and by the
    split and merge legs of a live exchange. -/
def claimAccounts (r dec user underlying mint escrow yesMint yes noMint no auth token : Pubkey) :
    List (Pubkey × Bool × Bool) :=
  [(r, true, false), (dec, false, false), (user, false, true), (underlying, true, false),
   (mint, false, false), (escrow, true, false), (yesMint, true, false), (yes, true, false),
   (noMint, true, false), (no, true, false), (auth, false, false), (token, false, false)]

theorem claimWritableSizes (r dec user underlying mint escrow yesMint yes noMint no auth token : Pubkey)
    (width : ClaimWidths c (metasOf (claimAccounts r dec user underlying mint escrow yesMint yes noMint no auth token))
      sg ix pid) :
    ∀ k signer, (k, true, signer) ∈ claimAccounts r dec user underlying mint escrow yesMint yes noMint no auth token →
      (c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  obtain ⟨count, sized⟩ := width
  intro k signer member
  simp [claimAccounts] at member
  rcases member with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (sized Claims.Move.record (by decide)).1
  · exact (sized Claims.Move.underlying (by decide)).1
  · exact (sized Claims.Move.escrow (by decide)).1
  · exact (sized Claims.Move.passMint (by decide)).1
  · exact (sized Claims.Move.passTokens (by decide)).1
  · exact (sized Claims.Move.failMint (by decide)).1
  · exact (sized Claims.Move.failTokens (by decide)).1

private theorem redeemCallSized : Handler.WellSized Redeem.claim := by
  refine ⟨?_, fun _ _ _ => ?_, ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  · change (((8 : UInt64) + 7) &&& 0xfffffffffffffff8) = 8
    decide
  · change 1 ≤ (8 : Nat)
    decide
  · change (((904 : UInt64) + 7) &&& 0xfffffffffffffff8) = 904
    decide
  · change 40 + 72 * 12 ≤ (904 : Nat)
    decide
  · change STACK_MEM_LO.toNat + 8 + 0 + 904 ≤ (STACK_MEM_HI - 40).toNat
    decide

private theorem redeemRow {entry : Ptr → SolanaM Unit} (member : (5, entry) ∈ Timed.rows) :
    entry = Claims.redeem := by
  simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
  all_goals first | exact absurd h.1 (by decide) | exact h.2

private theorem projectRedeemCall (x : Query.Inputs (Fin Redeem.count))
    (dep : Deployed pid Timed.dispatch host linked) (live : Funded pid c)
    (accepted : AcceptedAll host pid [5] (Handler.calledWith x Redeem.claim () c.slot ()) pid [] c d)
    (outside : ∀ k, (∀ signer, (k, true, signer) ∉ Handler.calledWith x Redeem.claim () c.slot ()) →
      d.acctOrEmpty k = c.acctOrEmpty k) : Funded pid d ∧ project pid c = project pid d := by
  apply projectSelfCall dep accepted outside live
  intro a z nested
  obtain ⟨entry, signers, data, trace, member, bounds, ran⟩ := calleeRow (op := 5) (rest := []) nested
  rw [redeemRow member] at ran
  refine ⟨claimRedeemFrame bounds ran, ?_⟩
  exact claimWritableSizes (x.key Redeem.record) (x.key Redeem.decision) (x.key Redeem.authority)
    (x.key Redeem.underlying) (x.key Redeem.collateralMint) (x.key Redeem.escrow)
    (x.key Redeem.passMint) (x.key Redeem.passTokens) (x.key Redeem.failMint)
    (x.key Redeem.failTokens) (x.key Redeem.claimAuthority) (x.key Redeem.tokenProgram)
    (claimRedeemSizes bounds ran)

/-- Both LP redemption opcodes go through the same signed claim. The caller
    has no writes of its own before that call or after it. -/
theorem projectLpRedeem (isQuote : Bool) (bounds : AgaveTxBounds c ms sg ix)
    (live : Funded pid c) (dep : Deployed pid Timed.dispatch host linked)
    (ran : RanLinked linked host (if isQuote then LP.redeemQuote else LP.redeemBase) c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : (if isQuote then LP.redeemQuote else LP.redeemBase) =
      exactly Redeem.count (Handler.entryPda
        ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff)
        (Redeem.handler isQuote) Err.invalidArgument) Err.invalidArgument := by
    cases isQuote
    · change LP.redeemBase = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
    · change LP.redeemQuote = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨st, post, listed, own, same, stack, now, time, _, _, privileges, lens, rent, _, _, executed, rfl, _⟩ := ran
  have inner := (CheckedDispatch.exactly_ok bounds same executed (by decide)).2
  obtain ⟨count, b, w, is, unique, full, _, _, _, fresh, sp, slot, _, handler, record, run, unix⟩ :=
    Handler.entryPda_checked (Redeem.handler isQuote) bounds same stack now inner (by decide)
  subst b
  let idx := prefixIndex Redeem.count count
  let x := trailingInputs c ms sg ix pid idx Redeem.count
  let b := canonical bounds pid
  let sign := ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff).signer x
  have safe := Proofs.lpRedemptionBounds isQuote sign c.slot
  obtain ⟨v, new, before, done, _, _, _, _, _, _, _, _, only, memory, wrote, stepped, agree, _⟩ :=
    Handler.ran_parsed (Redeem.handler isQuote sign c.slot) safe.2 safe.1 b count full fresh run
  have low : before.stackSp = STACK_MEM_HI - 184 := by rw [only]; exact sp
  have right : before.callerSlotPrivileges = b.sPre.callerSlotPrivileges := by
    rw [only]
    exact record.privileges.trans privileges
  have length : before.callerSlots = b.sPre.callerSlots := by
    rw [only]
    exact record.dataLens.trans lens
  have clock : before.sysvars = c.sysvars := by
    rw [only]
    simp only [SvmState.sysvars, Chain.sysvars, slot, unix, time, record.rent, rent]
  have model : Deployed pid Timed.dispatch before.cpiHandler before.linkedCalleeProgs := by
    rw [only]
    change Deployed pid Timed.dispatch w.cpiHandler w.linkedCalleeProgs
    rw [handler, record.linked, listed, own]
    exact dep
  have clean : MemStackOr b.sPre before (dirtyData b []) := memory
  have space : STACK_MEM_LO.toNat + 8 + 160 + 904 ≤ before.stackSp.toNat ∧
      before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    exact ⟨by decide, by decide⟩
  obtain ⟨accepted, outside⟩ := selfCall redeemCallSized rfl (v := v) (new := new) (slot := c.slot)
    (signer := some (.checked sign)) (err := Err.incorrectProgramId)
    bounds count unique (dirty := []) (by intro _ h; cases h) clean space right length clock model.1 stepped
  have initial : RewardFrame c (commitIx c ms sg before) := by
    have empty : Wrote c (commitIx c ms sg before) pid [] := wrote
    intro k
    rw [empty.others k (by simp)]
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨funded, first⟩ := projectRewardFrame live initial
  obtain ⟨funded', second⟩ := projectRedeemCall x model funded accepted outside
  have finalFrame : RewardFrame (commitIx c ms sg done) (commitIx c ms sg post) := by
    intro k
    have sameAccount : (commitIx c ms sg post).acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [agree]
    rw [sameAccount]
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨funded'', third⟩ := projectRewardFrame funded' finalFrame
  exact ⟨funded'', first.trans (second.trans third)⟩

end Percolator.Futarchy.GovernanceBridge
