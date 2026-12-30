import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.CallOurs
import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.CalleeDeployed
import Percolator.Verify.FutarchyDeployed
import Percolator.Verify.FutarchyRewardFrames

/-!
# Opening a Reward auction through an external Core

The runtime owner rule applies to any other Core program, including
linked calls. A nonzero claim to the deployed caller itself cannot
succeed, as it would submit seven accounts to its proposal row.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

theorem projectForeign (live : Funded pid c) (kept : OursKept pid c d) (given : GivenZero pid c d) :
    Funded pid d ∧ project pid c = project pid d := by
  apply preserveProjection
  intro k seen
  by_cases own : (c.acctOrEmpty k).owner = pid
  · obtain ⟨same, more⟩ := kept k own
    have was : Visible pid (c.acctOrEmpty k) := by
      rw [same] at seen
      exact seen.elim id fun h => h
    have before := live k was
    refine ⟨before, ?_, by rw [same], by rw [same]⟩
    intro no
    have le := UInt64.le_iff_toNat_le.mp more
    rw [no, UInt64.toNat_zero] at le
    exact before (UInt64.toNat_inj.mp (Nat.le_zero.mp le))
  · have now := seen.resolve_left fun was => own was.1
    have zeros := given k own now.1
    have long : 4 ≤ (d.acctOrEmpty k).data.size := by
      rcases now.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide
    have zeroByte (i : Nat) (hi : i < 4) : byteArrayRead (d.acctOrEmpty k).data i = 0 := by
      have inside := Nat.lt_of_lt_of_le hi long
      have byte := zeros i inside (by omega)
      unfold byteArrayRead
      rw [dite_eq_left inside]
      simp only [ByteArray.get!] at byte
      rw [getElem!_pos _ _ (by simpa using inside)] at byte
      exact byte
    have blank : byteArrayReadU32 (d.acctOrEmpty k).data 0 = 0 := by
      unfold byteArrayReadU32
      simp only [zeroByte 0 (by decide), zeroByte 1 (by decide), zeroByte 2 (by decide),
        zeroByte 3 (by decide), Nat.zero_add]
      rfl
    rcases now.2 with ⟨_, magic⟩ | ⟨_, magic⟩
    · exact absurd (blank.symm.trans magic) (by decide)
    · exact absurd (blank.symm.trans magic) (by decide)

private theorem claimSized : Handler.WellSized claimCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 7 ≤ 544
    decide
  · change STACK_MEM_LO.toNat + 16 + 0 + 544 ≤ (STACK_MEM_HI - 40).toNat
    decide

/-- What is left to check for a round. This premise is false for a
    distinct Core program and for a round that collects no fees. -/
def RoundSelfCall (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) : Prop :=
  ∃ count : Start.count ≤ ms.length,
    let x := Query.trailingInputs c ms sg ix pid (prefixIndex Start.count count) Start.count
    let sign := (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).signer x
    x.key Start.core = pid ∧ ∃ a, (Seed.roundHandler sign c.slot).read.eval x = .ok a ∧ a.auction.claim ≠ 0

theorem projectRound (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.startAuction c ms sg ix pid d calls)
    (self : RoundSelfCall c ms sg ix pid → Funded pid d ∧ project pid c = project pid d) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.startAuction = CheckedDispatch.exactly Start.count
      (Handler.entryPda (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff)
        Seed.roundHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨count, a, plan, b, before, done, saw, _, sat, read, _, _, at_, memory, low, _, _, _, policy,
    unlinked, _, _, lens, slots, wrote, stepped, agree, _⟩ :=
    Handler.ran_pda Seed.roundHandler (fun s => by dsl_safe Seed.roundHandler s c.slot)
      (fun s => by dsl_bounded Seed.roundHandler s c.slot) bounds inner (by decide)
  let x := Query.trailingInputs c ms sg ix pid (prefixIndex 10 count) 10
  let sig := (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).signer x
  let writes := [(x.key Start.config, (startConfigWrites a.auction plan).words),
    (x.key Start.epoch, (startEpochWrites a.auction c.slot plan).words)]
  have records : ∀ p ∈ writes, ∃ r, c.accts p.1 = some r ∧ ¬ GovernanceWidth r := by
    intro p mem
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact rewardRecordFrame saw (sat _ (List.Mem.head _)) rfl (size := 392) rfl (by decide)
    · exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
        rfl (size := 96) rfl (by decide)
  have first : RewardFrame c (commitIx c ms sg before) :=
    rewardFrame (writes := writes) (passed := [])
      (WroteBut.of_agree wrote (fun _ _ => rfl) wrote.slot) records (fun _ h => nomatch h)
  obtain ⟨funded, eq⟩ := projectRewardFrame live first
  have bridge (both : OursKept pid (commitIx c ms sg before) (commitIx c ms sg done) ∧
      GivenZero pid (commitIx c ms sg before) (commitIx c ms sg done)) :
      Funded pid d ∧ project pid c = project pid d := by
    have same (j : Pubkey) : d.acctOrEmpty j = (commitIx c ms sg done).acctOrEmpty j := by
      unfold Chain.acctOrEmpty
      rw [agree]
    have kept : OursKept pid (commitIx c ms sg before) d := by
      intro j own
      rw [same]
      exact both.1 j own
    have given : GivenZero pid (commitIx c ms sg before) d := by
      intro j free mine
      rw [same] at mine ⊢
      exact both.2 j free mine
    have last := projectForeign funded kept given
    exact ⟨last.1, eq.trans last.2⟩
  change (if a.auction.claim != 0 then claimCall.toAfterSigned sig a.auction c.slot plan
      (Query.trailingCursor b (prefixIndex 10 count) 10) else pure ()) before = .ok () done at stepped
  split at stepped
  · rename_i paid
    by_cases same : x.key Start.core = pid
    · exact self ⟨count, same, a, read, bne_iff_ne.mp paid⟩
    apply bridge
    unfold BoundCpiSpecExt.toAfterSigned at stepped
    refine Handler.ours_kept_by_call (v := a.auction) (slot := c.slot) (new := plan)
      (signer := some (.checked sig)) (err := claimCall.err) claimSized b
      (fun j nd => (slots j nd).1) count (fun j => (at_ j).1) memory ?_ policy
      unlinked (fun mine => same ((at_ Start.core).2.symm.trans mine)) lens stepped
    rw [low]
    change STACK_MEM_LO.toNat + 16 + 160 + 544 ≤ _ ∧ _
    exact ⟨by decide, by decide⟩
  · cases stepped
    exact bridge ⟨fun _ _ => ⟨rfl, UInt64.le_refl _⟩, fun _ no yes => absurd yes no⟩

open LeanSVM.Verify.Query LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.DslMultiWrite

/-- A successful claim would pass seven accounts. The deployed program
    interprets the same byte as Propose, which accepts exactly three. -/
private theorem noClaimAtSelf {accounts : List (Pubkey × Bool × Bool)} {amount : UInt64}
    (seven : accounts.length = 7)
    (nested : CalleeRan pid Timed.dispatch (IxOp.claimReward :: u64ToLeBytes amount) accounts c d) :
    False := by
  have arity := calleeArity nested
  rw [metasOf, List.length_map, seven] at arity
  exact absurd arity (by decide)

/-- The host implements the actual deployed dispatcher at its own address.
    No assumption about what a foreign Core does enters this proof. -/
theorem projectRoundDeployed {linked : List (List UInt8)} {host : VerifyCpiHandler}
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (deployed : Deployed pid Timed.dispatch host linked)
    (ran : RanWith host Seed.startAuction c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  apply projectRound bounds live ran.ranCalling
  rintro ⟨_, self, selected, read', nonzero⟩
  exfalso
  have row : Seed.startAuction = CheckedDispatch.exactly Start.count
      (Handler.entryPda (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff)
        Seed.roundHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  obtain ⟨st, post, own, same, stack, now, time, _, _, privileges, lens, rent, _, _, run, _⟩ := ran
  rw [row] at run
  have inner := (CheckedDispatch.exactly_ok bounds same run (by decide)).2
  obtain ⟨count, b, w, is, unique, full, _, _, _, fresh, sp, slot, _, handler, record, parsed, unix⟩ :=
    Handler.entryPda_checked Seed.roundHandler bounds same stack now inner (by decide)
  subst b
  let idx := prefixIndex Start.count count
  let x := trailingInputs c ms sg ix pid idx Start.count
  let b := canonical bounds pid
  let sig := (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).signer x
  let g := Seed.roundHandler sig c.slot
  obtain ⟨a, plan, before, done, _, _, _, read, _, _, _, _, only, memory, _, stepped,
    _, _, writes, _⟩ :=
    Handler.ran_parsed g (by dsl_safe Seed.roundHandler sig c.slot)
      (by dsl_bounded Seed.roundHandler sig c.slot) b count full fresh parsed
  have matchRead : a = selected := Except.ok.inj (read.symm.trans read')
  have paid : (a.auction.claim != 0) = true := bne_iff_ne.mpr (matchRead.symm ▸ nonzero)
  change (if a.auction.claim != 0 then claimCall.toAfterSigned sig a.auction c.slot plan
      (trailingCursor b idx Start.count) else pure ()) before = .ok () done at stepped
  rw [ite_eq_left paid] at stepped
  unfold BoundCpiSpecExt.toAfterSigned at stepped
  have writable : ∀ i ∈ slotsListN 2 (fun j => idx (g.targets j)), metaIsWritable ms (b.key i) = true := by
    intro i member
    obtain ⟨j, rfl⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact writes j
  have priv : before.callerSlotPrivileges = b.sPre.callerSlotPrivileges := by
    rw [only]
    exact record.privileges.trans privileges
  have length : before.callerSlots = b.sPre.callerSlots := by
    rw [only]
    exact record.dataLens.trans lens
  have clock : before.sysvars = c.sysvars := by
    rw [only]
    simp only [SvmState.sysvars, Chain.sysvars, slot, unix, time, record.rent, rent]
  have caller : before.cpiHandler = host := by rw [only]; exact handler.trans own
  obtain ⟨mem, inv, mem', shown, accepted, _⟩ :=
    Handler.answered_of_invoke claimSized (v := a.auction) (new := plan) (slot := c.slot)
      (signer := some (.checked sig)) (err := claimCall.err) (pid := pid)
      bounds count unique writable memory (by
        rw [only, sp]
        change STACK_MEM_LO.toNat + 16 + 160 + 544 ≤ _ ∧ _
        exact ⟨by decide, by decide⟩) priv length clock stepped
  change x.key claimCall.progSlot = pid at self
  change Presents mem inv (x.key claimCall.progSlot) _ _ _ at shown
  rw [self] at shown
  rw [caller] at accepted
  obtain ⟨_, _, _, _, nested, _⟩ := deployed.2 _ _ _ _ _ _ shown accepted
  exact noClaimAtSelf (amount := a.auction.claim) (accounts := Handler.calledWith x claimCall a.auction c.slot plan)
    rfl nested

end Percolator.Futarchy.GovernanceBridge
