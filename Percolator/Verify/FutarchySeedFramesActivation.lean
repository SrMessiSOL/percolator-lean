import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import Percolator.Verify.FutarchySeedPayment
import Percolator.Verify.FutarchySeedFrames

/-!
# The two initial payments into the protocol pool

Both token transfers are recovered from the invocation. Their byte
footprints ensure that all governance accounts survive the two payments.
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

private theorem activationToken {t : UInt64} {x : Query.Inputs (Fin 8)} {a : Funding} {sign : PdaSigner (Fin 8)}
    (read : (activateHandler sign t).read.eval x = .ok a) : x.key Activate.token = splTokenProgId := by
  dsl_unpack activateHandler at read
  obtain ⟨_, token, _⟩ := read
  exact (DslArith.pubkeyEq4_eq_true_iff _ _).mp token

private theorem activationSafe (s : PdaSigner (Fin 8)) (t : UInt64) :
    (activateHandler s t).toUpdateN.Safe := by dsl_safe activateHandler s t

private theorem activationBounded (s : PdaSigner (Fin 8)) (t : UInt64) :
    (activateHandler s t).toUpdateN.Bounded := by dsl_bounded activateHandler s t

open Payment in
private theorem activationFrame (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Activate.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true)
    (inj : ∀ i j, idx i = idx j → i = j)
    {before mid done : SvmState} {v : Funding} {new : Unit} {sign : PdaSigner (Fin Activate.count)}
    (reserved : (CallSigner.optReserve (some (.checked sign))).toNat = 160)
    (token : b.key (idx Activate.token) = splTokenProgId)
    (memory : MemStackOr b.sPre before (dirtyData b (slotsListN 1 fun _ => idx Activate.pool)))
    (low : before.stackSp = STACK_MEM_HI - 184)
    (policy : CpiPolicyNested pid before.cpiHandler)
    (lens : before.callerSlots = b.sPre.callerSlots)
    (paid : (Activate.send Activate.escrow Activate.baseDest Funding.coins).toAfterSigned sign v c.slot new
      (trailingCursor b idx Activate.count) before = .ok () mid)
    (sent : (Activate.send Activate.quoteVault Activate.quoteDest Funding.matched).toAfterSigned sign v c.slot new
      (trailingCursor b idx Activate.count) mid = .ok () done)
    (agree : ∀ j, d.accts j = (commitIx c ms sg done).accts j)
    (initial : RewardFrame c (commitIx c ms sg before)) : RewardFrame c d := by
  have ne {i j : Fin Activate.count} (h : i ≠ j) : idx i ≠ idx j := fun e => h (inj i j e)
  obtain ⟨first, handler, slots, sp⟩ := SeedPayment.perform b idx full inj Activate.escrow Activate.baseDest
    (by decide) (by decide) (by decide) Funding.coins reserved token policy lens
    (fun i _ => b.hdr_unchanged_of_inDirtyDataSlots memory (full i)) (by rw [low]; decide) paid
  rw [low] at sp
  have hdr (i) (m : i ∈ [Activate.quoteVault, Activate.quoteDest, Activate.authority, Activate.token]) :
      AccMemUnchanged b.sPre mid (b.slotPtr (idx i).val) 88 := by
    apply headers first (full _) (full _) (full i)
    · apply ne; revert m; revert i; decide
    · apply ne; revert m; revert i; decide
    · exact b.hdr_unchanged_of_inDirtyDataSlots memory (full i)
  have room : STACK_MEM_LO.toNat + 432 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    ⟨Nat.le_trans (by decide) sp.1, Nat.le_trans sp.2 (by decide)⟩
  obtain ⟨second, _⟩ := SeedPayment.perform b idx full inj Activate.quoteVault Activate.quoteDest
    (by decide) (by decide) (by decide) Funding.matched reserved token (by rw [handler]; exact policy)
    (slots.trans lens) hdr room sent
  intro j
  have wallet {i : Fin ms.length} (h : b.nonDup i = true) (eq : j = b.key i)
      (was : (b.acct i).data.size = 165) (now : done.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      (d.acctOrEmpty j).data.size = (c.acctOrEmpty j).data.size ∧
      (GovernanceWidth (c.acctOrEmpty j) → d.acctOrEmpty j = c.acctOrEmpty j) := by
    subst j
    obtain ⟨a, z⟩ := tokenSize h was now
    have e : d.acctOrEmpty (b.key i) = (commitIx c ms sg done).acctOrEmpty (b.key i) := by
      unfold Chain.acctOrEmpty
      rw [agree]
    refine ⟨(congrArg (fun acc : ChainAcct => acc.data.size) e).trans (z.trans a.symm), fun seen => False.elim ?_⟩
    unfold GovernanceWidth at seen
    rw [a] at seen
    exact absurd seen (by decide)
  by_cases a : j = b.key (idx Activate.quoteVault)
  · exact wallet (full _) a second.source second.newSource
  by_cases z : j = b.key (idx Activate.quoteDest)
  · exact wallet (full _) z second.dest second.newDest
  by_cases x : j = b.key (idx Activate.escrow)
  · exact wallet (full _) x first.source
      ((untouchedLength second (full _) (full _) (full Activate.escrow)
        (ne (by decide)) (ne (by decide))).trans first.newSource)
  by_cases y : j = b.key (idx Activate.baseDest)
  · exact wallet (full _) y first.dest
      ((untouchedLength second (full _) (full _) (full Activate.baseDest)
        (ne (by decide)) (ne (by decide))).trans first.newDest)
  have same : d.accts j = (commitIx c ms sg before).accts j := by
    refine (agree j).trans (commitIx_agree b.hB ?_ ?_)
    · intro k hk key nd _ from_ to_
      have apart (i : Fin Activate.count) (diff : j ≠ b.key (idx i)) : (idx i).val ≠ k := fun h => diff (by
        change j = (ms[(idx i).val]'(idx i).isLt).key
        subst h
        exact key.symm)
      rw [← key] at to_
      exact (outside second (full _) (full _) hk nd (apart _ a) (apart _ z) from_ to_).trans
        (outside first (full _) (full _) hk nd (apart _ x) (apart _ y) from_ to_)
    · intro k hk key nd
      exact (len_after_writes b memory hk nd).trans (by rw [key])
  have eq : d.acctOrEmpty j = (commitIx c ms sg before).acctOrEmpty j := by
    unfold Chain.acctOrEmpty
    rw [same]
  rw [eq]
  exact initial j

theorem projectActivation (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.activate c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.activate = exactly Activate.count
      (Handler.entryPda (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff)
        activateHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨st, post, same, stack, now, _, _, _, _, lens, _, policy, _, run, rfl, _⟩ := inner
  obtain ⟨count, b, w, is, _, full, _, _, _, fresh, sp, slot, _, handler, record, run, _⟩ :=
    Handler.entryPda_checked activateHandler bounds same stack now run (by decide)
  subst b
  let idx := prefixIndex Activate.count count
  let x := trailingInputs c ms sg ix pid idx Activate.count
  let b := canonical bounds pid
  let sign := (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff).signer x
  obtain ⟨v, new, before, done, _, saw, sat, read, _, _, _, _, only, memory, wrote, stepped,
    agree, _, _, _⟩ :=
    Handler.ran_parsed (activateHandler sign c.slot) (activationSafe _ _) (activationBounded _ _)
      b count full fresh run
  have token : x.key Activate.token = splTokenProgId := activationToken read
  have initial : RewardFrame c (commitIx c ms sg before) := by
    refine rewardFrame (WroteBut.of_agree (passed := []) wrote (fun _ _ => rfl) rfl) ?_ (by intro _ h; cases h)
    intro p mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
      rfl (size := Spot.Pool.size) rfl (by decide)
  have low : before.stackSp = STACK_MEM_HI - 184 := by rw [only]; exact sp
  have length : before.callerSlots = b.sPre.callerSlots := by
    rw [only]
    exact record.dataLens.trans lens
  have model : CpiPolicyNested pid before.cpiHandler := by
    rw [only]
    exact handler ▸ policy
  simp only [activateHandler] at stepped
  obtain ⟨⟨⟩, mid, first, second⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  exact projectRewardFrame live (activationFrame (v := v) (new := new) (sign := sign) b idx full
    (fun _ _ => prefixIndex_injective) rfl token memory low model length first second agree initial)

end Percolator.Futarchy.GovernanceBridge
