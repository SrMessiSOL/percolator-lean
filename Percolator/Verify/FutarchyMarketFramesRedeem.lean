import Percolator.Verify.FutarchyClaimFrames
import Percolator.Futarchy.Proofs.LP

/-!
# LP redemption and the claims dispatcher

Opcodes 13 and 14 make a single signed call to this program. A successful
outer run determines its target, data, accounts and committed result. The
last step needs an explicit link to the nested execution of opcode 5.
The generic nested CPI policy alone does not supply that link.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.LP

set_option maxHeartbeats 300000
set_option maxRecDepth 2048

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall} {host : VerifyCpiHandler}

private def lpGate : PdaGate (Fin Redeem.count) :=
  (Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff

private theorem redeemSized : Handler.WellSized Redeem.claim := by
  refine ⟨rfl, fun _ _ _ => ?_, rfl, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals exact Nat.le_of_ble_eq_true rfl

/-- The exact self-call made by an LP redemption. The outer handler has
    no local writes, so this call starts on the original chain. -/
theorem lpRedeemCall (isQuote : Bool) (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanWith host (if isQuote then LP.redeemQuote else LP.redeemBase) c ms sg ix pid d calls) :
    ∃ count : Redeem.count ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex Redeem.count count) Redeem.count
      AfterCall host pid [5] (Handler.calledWith x Redeem.claim () c.slot ()) c d := by
  have row : (if isQuote then LP.redeemQuote else LP.redeemBase) =
      exactly Redeem.count
        (Handler.entryPda lpGate (Redeem.handler isQuote) Err.invalidArgument)
        Err.invalidArgument := by
    cases isQuote
    · change LP.redeemBase = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
    · change LP.redeemQuote = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨st, post, own, same, stack, now, unix, none, -, privilegesAre, lensAre, rent,
    -, -, run, rfl, -⟩ := ran
  obtain ⟨_, inner⟩ := exactly_ok bounds same run (by decide)
  have signed : Handler.signedEntryWith lpGate (Redeem.handler isQuote) Redeem.claim
      (fun _ _ _ => true) Err.invalidArgument (by rfl) (fun _ _ _ => rfl) ACC_MEM_LO st = .ok () post :=
    inner
  have clock : st.sysvars = c.sysvars := by
    simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent]
  obtain ⟨count, v, new, b, w, before, done, is, unique, full, -, -, -, -, -, -, -, -, stores, frame,
    memory, low, -, handler, -, -, privileges, lens, -, wrote, stepped, agree, -, sys⟩ :=
    Handler.signed_from_with (Redeem.handler isQuote) (authority := lpGate) (call := Redeem.claim)
      (when_ := fun _ _ _ => true) (dupErr := Err.invalidArgument) (owned := rfl)
      (unsigned := fun _ _ _ => rfl) (fun s => (Proofs.lpRedemptionBounds isQuote s c.slot).2)
      (fun s => (Proofs.lpRedemptionBounds isQuote s c.slot).1)
      bounds same stack now none signed (by decide)
  subst is
  let idx := prefixIndex Redeem.count count
  let x := trailingInputs c ms sg ix pid idx Redeem.count
  let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) idx Redeem.count
  let signer := some (CallSigner.checked (lpGate.signer x))
  have call : invokeBoundExt Redeem.claim.target Redeem.claim.reserve Redeem.claim.ixReserve
      (p.slot Redeem.claim.progSlot) (Redeem.claim.data v c.slot new)
      (Redeem.claim.entries v c.slot new) signer p Redeem.claim.err before = .ok () done := stepped
  have program : x.key Redeem.claim.progSlot = pid := by
    obtain ⟨⟨⟩, _, check, _⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp call
    have target := ((requireProgTarget_ok_iff ..).mp check).2
    have address : Redeem.claim.target.read before p = pid := by
      rw [stores] at memory ⊢
      exact Handler.target_read (target := Redeem.claim.target) bounds count unique trivial
        (k := 0) (targets := nofun) (fields := nofun) frame (by intro i; exact Fin.elim0 i)
        (by intro i; exact Fin.elim0 i) memory
    exact ((canonical (ix := ix) (sg := sg) bounds pid).slot_hdr_info_of_unchanged
      (full Redeem.claim.progSlot)
      ((canonical bounds pid).hdr_unchanged_of_inDirtyDataSlots memory
        (full Redeem.claim.progSlot))).1.symm.trans (target.trans address)
  have room : STACK_MEM_LO.toNat + Redeem.claim.ixReserve.toNat +
      (CallSigner.optReserve signer).toNat + Redeem.claim.reserve.toNat ≤ before.stackSp.toNat ∧
      before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  have got := claimRawStepProgram (pid := pid) (s := before) (t := done)
    (err := Redeem.claim.err) redeemSized (v := v) (new := new) (slot := c.slot)
    (signer := signer) bounds count unique (dirty := []) (by simp) memory room
    (privileges.trans privilegesAre) (lens.trans lensAre) (sys.trans clock) program call
  rw [handler, own] at got
  have known : AfterCall host pid [5] (Handler.calledWith x Redeem.claim () c.slot ()) c
      (commitIx c ms sg done) :=
    got.of_same (c₀ := c) (fun k => wrote.others k (by simp)) rfl
  obtain ⟨mem, inv, mem', shown, accepted, others, answered⟩ := known
  have eq : ∀ k, (commitIx c ms sg post).acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
    intro k
    unfold Chain.acctOrEmpty
    rw [agree]
  refine ⟨count, mem, inv, mem', shown, accepted, fun k free => (eq k).trans (others k free), ?_⟩
  intro i a info hi index writable owner length
  rw [eq]
  exact answered i a info hi index writable owner length

/-- The runtime executed the nested claim with its actual account order,
    writable and signer flags, and returned its committed chain. This is
    a premise about self-dispatch and SPL linkage only. -/
def RedeemLink (host : VerifyCpiHandler) (pid : Pubkey) (c d : Chain) : Prop :=
  ∀ accounts, AfterCall host pid [5] accounts c d →
    let metas := accounts.map (fun e => (⟨e.1, e.2.1⟩ : TxAccMeta))
    let signers := (accounts.filter fun e => e.2.2).map Prod.fst
    let data : ByteArray := ⟨#[5]⟩
    AgaveTxBounds c metas signers data ∧ ClaimLinks c metas signers data pid ∧
      ∃ nested, RanCalling Claims.redeem c metas signers data pid d nested

/-- Both LP redemption opcodes inherit the preservation theorem for opcode 5. -/
theorem projectLpRedeem (isQuote : Bool) (bounds : AgaveTxBounds c ms sg ix)
    (live : Funded pid c) (link : RedeemLink host pid c d)
    (ran : RanWith host (if isQuote then LP.redeemQuote else LP.redeemBase) c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨_, called⟩ := lpRedeemCall isQuote bounds ran
  obtain ⟨valid, links, _, accepted⟩ := link _ called
  exact projectClaimRedeem valid live links accepted

end Percolator.Futarchy.GovernanceBridge
