import LeanSVM.Verify.TransferAccepted
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import Percolator.Verify.FutarchyClaimFrames
import Percolator.Verify.FutarchySeedFrames

/-!
# The two initial payments into the protocol pool

The initial token transfer is recovered from the concrete invocation.
The quote side still needs a call witness over the intermediate state.
Neither payment requires a prior assumption on the governance ledger.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CallRecord Percolator.Futarchy.Seed
open scoped LeanSVM.Verify LeanSVM.Verify.Query

set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

private theorem activationTransfer {src dst auth : Pubkey} {amount : UInt64} {cpi : VerifyCpiHandler}
    (policy : CpiPolicyNested pid cpi)
    (different : src ≠ dst) (other : dst ≠ auth)
    (made : AfterCall cpi splTokenProgId (SplTransfer.data amount)
      (SplTransfer.accounts src dst auth) c d) : RewardFrame c d := by
  obtain ⟨mem, inv, mem', shown, accepted, others, answered⟩ := made
  have model : ModelledInstruction splTokenProgId (SplTransfer.data amount) :=
    .inr ⟨rfl, 3, by decide, rfl⟩
  rw [policy.1 mem inv (model.isModelledCall shown)] at accepted
  have got := SplTransfer.transferred shown different other accepted answered
  intro k
  by_cases one : k = src
  · subst k
    refine ⟨got.sourceBytes.2.1, fun seen => False.elim ?_⟩
    unfold GovernanceWidth at seen
    rw [got.source.2.1] at seen
    exact absurd seen (by decide)
  by_cases two : k = dst
  · subst k
    refine ⟨got.destinationBytes.2.1, fun seen => False.elim ?_⟩
    unfold GovernanceWidth at seen
    rw [got.destination.2.1] at seen
    exact absurd seen (by decide)
  rw [others k (by intro s; simp [SplTransfer.accounts, one, two])]
  exact ⟨rfl, fun _ => rfl⟩

private theorem activationSized :
    Handler.WellSized (Activate.send Activate.escrow Activate.baseDest Funding.coins) := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [Activate.send, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private theorem activationToken {t : UInt64} {x : Query.Inputs (Fin 8)} {a : Funding} {sign : PdaSigner (Fin 8)}
    (read : (activateHandler sign t).read.eval x = .ok a) : x.key Activate.token = splTokenProgId := by
  dsl_unpack activateHandler at read
  obtain ⟨_, token, _⟩ := read
  exact (DslArith.pubkeyEq4_eq_true_iff _ _).mp token

private theorem activationSafe (s : PdaSigner (Fin 8)) (t : UInt64) :
    (activateHandler s t).toUpdateN.Safe := by dsl_safe activateHandler s t

private theorem activationBounded (s : PdaSigner (Fin 8)) (t : UInt64) :
    (activateHandler s t).toUpdateN.Bounded := by dsl_bounded activateHandler s t

/-- Only the quote call after the base transfer is left as a linkage premise.
    It concerns a real successful pair and the exact states of its two instructions. -/
def ActivationQuoteLink (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : Prop :=
  ∀ (bounds : AgaveTxBounds c ms sg ix) (count : Activate.count ≤ ms.length),
    let idx := prefixIndex Activate.count count
    let x := trailingInputs c ms sg ix pid idx Activate.count
    let b := canonical bounds pid
    let p := trailingCursor b idx Activate.count
    let sign := (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff).signer x
    ∀ (v : Funding) (new : Unit) (before mid done : SvmState),
    ((ms.take Activate.count).map TxAccMeta.key).Nodup →
    x.key Activate.token = splTokenProgId →
    MemStackOr b.sPre before (dirtyData b (slotsListN 1 fun _ => idx Activate.pool)) →
    before.stackSp = STACK_MEM_HI - 184 → CpiPolicyNested pid before.cpiHandler →
    before.callerSlotPrivileges = b.sPre.callerSlotPrivileges → before.callerSlots = b.sPre.callerSlots →
    before.sysvars = c.sysvars →
    (Activate.send Activate.escrow Activate.baseDest Funding.coins).toAfterSigned sign v c.slot new p before =
      .ok () mid →
    (Activate.send Activate.quoteVault Activate.quoteDest Funding.matched).toAfterSigned sign v c.slot new p mid =
      .ok () done →
    AfterCall before.cpiHandler splTokenProgId (SplTransfer.data v.coins)
      (SplTransfer.accounts (x.key Activate.escrow) (x.key Activate.baseDest) (x.key Activate.authority))
      (commitIx c ms sg before) (commitIx c ms sg mid) →
    AfterCall before.cpiHandler splTokenProgId (SplTransfer.data v.matched)
      (SplTransfer.accounts (x.key Activate.quoteVault) (x.key Activate.quoteDest) (x.key Activate.authority))
      (commitIx c ms sg mid) (commitIx c ms sg done)

theorem projectActivation (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (link : ActivationQuoteLink c ms sg ix pid)
    (ran : RanCalling Seed.activate c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.activate = exactly Activate.count
      (Handler.entryPda (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff)
        activateHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨st, post, same, stack, now, time, _, _, privileges, lens, rent, policy, _, run, rfl, _⟩ := inner
  obtain ⟨count, b, w, is, unique, full, _, _, _, fresh, sp, slot, _, handler, record, run, unix⟩ :=
    Handler.entryPda_checked activateHandler bounds same stack now run (by decide)
  subst b
  let idx := prefixIndex Activate.count count
  let x := trailingInputs c ms sg ix pid idx Activate.count
  let b := canonical bounds pid
  let sign := (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff).signer x
  obtain ⟨v, new, before, done, _, saw, sat, read, _, _, _, _, only, memory, wrote, stepped,
    agree, _, writes, _⟩ :=
    Handler.ran_parsed (activateHandler sign c.slot) (activationSafe _ _) (activationBounded _ _)
      b count full fresh run
  have token : x.key Activate.token = splTokenProgId := activationToken read
  have different := seedDistinct (x := x) (saw.keys ▸ unique)
  have initial : RewardFrame c (commitIx c ms sg before) := by
    refine rewardFrame (WroteBut.of_agree (passed := []) wrote (fun _ _ => rfl) rfl) ?_ (by intro _ h; cases h)
    intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
      rfl (size := Spot.Pool.size) rfl (by decide)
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
  have model : CpiPolicyNested pid before.cpiHandler := by
    rw [only]
    exact handler ▸ policy
  have writable : ∀ i ∈ slotsListN 1 (fun _ => idx Activate.pool), metaIsWritable ms (b.key i) = true := by
    intro i member
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact writes j
  simp only [activateHandler] at stepped
  obtain ⟨⟨⟩, mid, first, second⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  have sent : AfterCall before.cpiHandler splTokenProgId (SplTransfer.data v.coins)
      (SplTransfer.accounts (x.key Activate.escrow) (x.key Activate.baseDest) (x.key Activate.authority))
      (commitIx c ms sg before) (commitIx c ms sg mid) := by
    refine claimRawStepProgram activationSized (v := v) (new := new) (slot := c.slot)
      (signer := some (.checked sign)) (err := Err.incorrectProgramId)
      bounds count unique writable memory ?_ right length clock token first
    rw [low]
    change STACK_MEM_LO.toNat + 16 + 160 + 256 ≤ _ ∧ _
    exact ⟨by decide, by decide⟩
  have paid := link bounds count v new before mid done unique token memory low model right length clock first second sent
  have base := activationTransfer model (different Activate.escrow Activate.baseDest (by decide))
    (different Activate.baseDest Activate.authority (by decide)) sent
  have quote := activationTransfer model (different Activate.quoteVault Activate.quoteDest (by decide))
    (different Activate.quoteDest Activate.authority (by decide)) paid
  have one := projectRewardFrame live initial
  have two := projectRewardFrame one.1 base
  have three := projectRewardFrame two.1 (d := commitIx c ms sg post) (by
    intro k
    have same : (commitIx c ms sg post).acctOrEmpty k = (commitIx c ms sg done).acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [agree]
    rw [same]
    exact quote k)
  exact ⟨three.1, one.2.trans (two.2.trans three.2)⟩

end Percolator.Futarchy.GovernanceBridge
