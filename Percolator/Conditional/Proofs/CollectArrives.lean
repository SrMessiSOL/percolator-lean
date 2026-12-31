import Percolator.Conditional.Audit.CollectArrives
import Percolator.Conditional.Proofs.Collect
import Percolator.Conditional.Proofs.Post
import Percolator.Reward.Proofs.ClaimArrives

/-! # Follow the actual Core call of op 5

The only local write before calling Core is to the Reward record. The
seven accounts passed to ClaimReward are separate from that record.
The contents on each side of the CPI come from the SDK's deployment
contract. The transfer and change to the market use Reward's Core proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.CollectArrives
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslPdaExt
open Percolator.Reward.Handlers Percolator.Reward.Handlers.Start
open Percolator.Reward.Rec (Reward)
open Percolator.Reward.Proofs.StartEpoch (claim_sized corePays checked)
open Percolator.Conditional.Audit.Collect Percolator.Conditional.Audit.CollectArrives

private def accounts (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.key dex, true, false), (d.key market, true, false), (d.key authority, false, true),
   (d.key quoteVault, true, false), (d.key quoteMint, false, false), (d.key dexVault, true, false),
   (d.key token, false, false)]

private theorem accepted (d : Call) (ok : d.ok) (deployed : CoreIsDeployed d)
    (v : StartRead) (read : startRead.eval d.inputs = .ok v) (positive : 0 < v.claim)
    (free : UInt64) (total : free.toNat = v.rollover.toNat + v.claim.toNat) :
    AcceptedAll d.cpi (d.key core) (Percolator.IxOp.claimReward :: u64ToLeBytes v.claim)
      (accounts d) d.pid [(d.key config, [(304, free)])] d.c d.committed := by
  let s := gate.signer d.inputs
  have linked : RanLinked d.linked d.cpi
      (Handler.signedEntry gate (Collect.checks s) claimCall Collect.always Err.invalidArgument)
      d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨post, run, valid⟩ := ok
    have result := d.result_of_run run valid
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [result]
    have calls : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [result]
    rw [d.at_start (Program.routes (Collect.row s))] at run
    have inner := (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2
    exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      d.policy, d.unlinked, inner, committed, calls.symm⟩
  have len := (Collect.onlyIf.2 d ok).2.2.2.2.1
  have seen := (Collect.read_iff d s v).mpr ⟨len, read⟩
  have computed := (Collect.computed s d.c.slot v ⟨0, free, 0, 0, 0⟩).mpr ⟨positive, free, total, rfl⟩
  exact Handler.accepted_signed_all (Collect.checks s) (call := claimCall)
    (Collect.safe s _) (Reads.collectBounded s _) claim_sized rfl d.fits linked d.enough seen computed
    rfl deployed.1

private def Same (a b : ChainAcct) : Prop :=
  b.lamports = a.lamports ∧ b.owner = a.owner ∧ b.data = a.data

private theorem sameOf {a b : ChainAcct} (h : CpiAccountSnapshot.of b = CpiAccountSnapshot.of a) :
    Same a b := by
  have lamports := congrArg (·.lamports) h
  have owner := congrArg (·.owner) h
  have bytes := congrArg (·.data) h
  simp only [CpiAccountSnapshot.of] at lamports owner bytes
  exact ⟨lamports, pubkeyToBytes_injective owner, ByteArray.ext (Array.toList_inj.mp bytes)⟩

private theorem ran (d : Call) (ok : d.ok) (deployed : CoreIsDeployed d)
    (v : StartRead) (read : startRead.eval d.inputs = .ok v) (positive : 0 < v.claim)
    (free : UInt64) (total : free.toNat = v.rollover.toNat + v.claim.toNat) :
    ∃ c₀ after : Chain, CalleeRan (d.key core) Percolator.Core.program
      (Percolator.IxOp.claimReward :: u64ToLeBytes v.claim) (accounts d) c₀ after ∧
      ∀ i ∈ [market, dexVault, quoteVault],
        (after.acctOrEmpty (d.key i)).data.size = (c₀.acctOrEmpty (d.key i)).data.size →
        (c₀.acctOrEmpty (d.key i)).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        Same (d.c.acctOrEmpty (d.key i)) (c₀.acctOrEmpty (d.key i)) ∧
          Same (after.acctOrEmpty (d.key i)) (d.committed.acctOrEmpty (d.key i)) := by
  have call := accepted d ok deployed v read positive free total
  obtain ⟨c₁, c₀, after, wrote, same, _, run, holds⟩ := call.ran deployed
  obtain ⟨n, distinct, _⟩ := Collect.onlyIf.2 d ok
  refine ⟨c₀, after, run, fun i listed size bound => ?_⟩
  have passed : (d.key i, true, false) ∈ accounts d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> simp [accounts]
  have untouched : c₁.acctOrEmpty (d.key i) = d.c.acctOrEmpty (d.key i) := by
    refine wrote.others _ ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    apply d.apart_of_distinct n distinct
    intro eq
    subst i
    exact (by decide : config ∉ [market, dexVault, quoteVault]) listed
  have before : Same (c₁.acctOrEmpty (d.key i)) (c₀.acctOrEmpty (d.key i)) :=
    sameOf (same (d.key i, true, false) passed)
  have lengths : (c₀.acctOrEmpty (d.key i)).data.size = (c₁.acctOrEmpty (d.key i)).data.size :=
    congrArg ByteArray.size before.2.2
  have back := holds (d.key i) false passed (size.trans lengths) (by rw [← lengths]; exact bound)
  rw [untouched] at before
  exact ⟨before, sameOf back⟩

private theorem credited (d : Call) (ok : d.ok) {v : StartRead} {r : StartPlan}
    (written : WroteBut d.c d.committed d.pid [(d.key config, [(304, r.rest)])]
      (Handler.passedTo d.inputs (some claimCall) v d.c.slot r)) :
    reward d d.committed = { reward d d.c with rollover := r.rest } := by
  obtain ⟨n, distinct, _, specs, _⟩ := Collect.onlyIf.2 d ok
  have record : IsRecord (d.c.acctOrEmpty (d.key config)) d.pid Reward.size Reward.marker :=
    ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
      (specs _ (List.Mem.head _))).2.2
  have aside : d.key config ∉ Handler.passedTo d.inputs (some claimCall) v d.c.slot r := by
    change d.key config ∉ [d.key dex, d.key market, d.key quoteVault, d.key dexVault]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide),
      d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
  let words : List Reward.Put := [.rollover r.rest]
  have data : (d.committed.acctOrEmpty (d.key config)).data =
      DslLifecycle.applyWordsBytes (d.c.acctOrEmpty (d.key config)).data (Reward.set words).words := by
    cases get : d.c.accts (d.key config) with
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) record.1
    | some a =>
      have now := written.written (d.key config, (Reward.set words).words) (.head _) aside a get
      change d.committed.accts (d.key config) = _ at now
      simp only [Chain.acctOrEmpty, get, now]
      exact TypedRecord.afterWrites_eq _ _
  unfold reward
  rw [data]
  exact Reward.readBytes_set _ words (Nat.le_of_eq record.2.2.1.symm)

theorem arrives : Arrives := by
  intro d ok deployed
  obtain ⟨v, r, read, positive, amount, _, total, _, written⟩ := Collect.effect d ok
  have small : (d.c.acctOrEmpty (d.key market)).data.size < 2 ^ 64 := by
    have h := d.fits.2.1 (d.metas[market.val]'(Nat.lt_of_lt_of_le market.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have facts := checked read small
  have fromCore : v.claim = accrued d d.c := amount
  have prior : v.rollover = (reward d d.c).rollover := facts.rollover
  have credit := credited d ok (v := v) (r := r) written
  obtain ⟨c₀, after, run, returned⟩ := ran d ok deployed v read positive r.rest total
  unfold accounts at run
  have nonzero : v.claim ≠ 0 := by
    intro zero
    rw [zero] at positive
    exact absurd positive (by decide)
  obtain ⟨szQ, balance, paid, szD, keptD, left, szM, keptM, debit⟩ :=
    corePays run nonzero
  obtain ⟨q₀, q₁⟩ := returned quoteVault (by decide) balance.2.1 (by rw [szQ]; decide)
  obtain ⟨d₀, d₁⟩ := returned dexVault (by decide) keptD (by rw [szD]; decide)
  obtain ⟨m₀, m₁⟩ := returned market (by decide) keptM (by rw [szM]; decide)
  rw [← fromCore]
  refine ⟨facts.core, facts.market, facts.quoteVault, positive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold accrued
    rw [m₁.2.2, debit, m₀.2.2, fromCore]
    exact UInt64.sub_self _
  · unfold ChainAcct.splAmount at left ⊢
    rw [d₁.2.2, ← d₀.2.2]
    exact left
  · unfold Percolator.Core.Audit.OnlyBalance Percolator.Core.Audit.OnlyBytes ChainAcct.splIsNative at balance ⊢
    rw [q₁.2.2, q₁.2.1, q₁.1, ← q₀.2.2, ← q₀.2.1, ← q₀.1]
    exact balance
  · unfold ChainAcct.splAmount at paid ⊢
    rw [q₁.2.2, ← q₀.2.2]
    exact paid
  · rw [credit, ← prior]
    exact total
  · rw [credit]

#print axioms arrives

end Percolator.Conditional.Proofs.CollectArrives
