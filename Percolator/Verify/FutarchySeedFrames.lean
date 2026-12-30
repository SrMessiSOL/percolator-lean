import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.PromiseHandler
import Percolator.Verify.FutarchyRewardFrames

/-!
# Retirement leaves the proposal ledger unchanged

Both the funding pool and the configuration have a layout distinct from
a realm or a proposal. If retirement burns purchased COIN, recover the
token account and mint sizes on both sides of the actual SPL call.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers

set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

/-- Writable accounts passed by a burn include the 82-byte mint. -/
theorem seedFrame {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    (wrote : WroteBut c d pid writes passed)
    (records : ∀ p ∈ writes, ∃ a, c.accts p.1 = some a ∧ ¬ GovernanceWidth a)
    (tokens : ∀ j ∈ passed, (d.acctOrEmpty j).data.size = (c.acctOrEmpty j).data.size ∧
      ¬ GovernanceWidth (c.acctOrEmpty j)) :
    RewardFrame c d := by
  intro j
  by_cases sent : j ∈ passed
  · have info := tokens j sent
    exact ⟨info.1, fun seen => (info.2 seen).elim⟩
  by_cases written : j ∈ writes.map Prod.fst
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp written
    obtain ⟨a, got, hidden⟩ := records p mem
    have now := wrote.written p mem sent a got
    have old : c.acctOrEmpty p.1 = a := by simp only [Chain.acctOrEmpty, got]
    refine ⟨?_, fun seen => (hidden (old ▸ seen)).elim⟩
    simp only [Chain.acctOrEmpty, got, now, TypedRecord.afterWrites_eq, DslLifecycle.applyWordsBytes_size]
  rw [wrote.others j written sent]
  exact ⟨rfl, fun _ => rfl⟩

theorem seedDistinct {n : Nat} {x : Query.Inputs (Fin n)} (unique : (List.ofFn x.key).Nodup) :
    ∀ i j : Fin n, i ≠ j → x.key i ≠ x.key j := by
  intro i j ne eq
  have pairs := List.pairwise_iff_getElem.mp unique
  rcases Nat.lt_trichotomy i.val j.val with less | equal | more
  · exact pairs i.val j.val (by simp) (by simp) less (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact eq)
  · exact ne (Fin.ext equal)
  · exact pairs j.val i.val (by simp) (by simp) more (by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact eq.symm)

private noncomputable abbrev retireSigner : PdaSigner (Fin 10) :=
  (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).signer
    ⟨fun _ => systemProgId, fun _ => ⟨systemProgId, systemProgId, 0, .empty, false⟩,
      fun _ => false, fun _ => false, .empty, systemProgId, []⟩

private noncomputable abbrev retireChecks (now : UInt64) :
    DslMultiWrite.VerifiedHandlerN 2 (Fin 10) 1 Seed.Shortfall.State UInt64 :=
  (Seed.Shortfall.handler retireSigner now).toVerifiedHandlerN

private theorem retireSafe (t : UInt64) : (retireChecks t).toUpdateN.Safe := by
  dsl_safe Seed.Shortfall.handler retireSigner t

private theorem retireBounded (t : UInt64) : (retireChecks t).toUpdateN.Bounded := by
  dsl_bounded Seed.Shortfall.handler retireSigner t

private theorem retireSized : Handler.WellSized Seed.Shortfall.destroy := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [Seed.Shortfall.destroy, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private theorem retireToken {t : UInt64} {x : Query.Inputs (Fin 10)} {a : Seed.Shortfall.State}
    (read : (retireChecks t).read.eval x = .ok a) : x.key Start.token = splTokenProgId := by
  change (Seed.Shortfall.handler retireSigner t).read.eval x = .ok a at read
  dsl_unpack Seed.Shortfall.handler at read
  obtain ⟨_, _, _, token, _⟩ := read
  exact (DslArith.pubkeyEq4_eq_true_iff _ _).mp token

private noncomputable abbrev retireEntry : Ptr → SolanaM Unit :=
  Handler.signedEntry (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff) retireChecks
    Seed.Shortfall.destroy (fun a _ _ => a.coins != 0) Err.invalidArgument

theorem projectAbandon (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.abandon c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.abandon = CheckedDispatch.exactly Start.count retireEntry Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := inner
  have called : RanWith st.cpiHandler retireEntry c ms sg ix pid d calls :=
    ⟨st, post, rfl, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked,
      run, after, recorded⟩
  have apart : StrictInput.Prefix 10 c ms sg ix pid := by
    exact (HandlerContract.StrictInput.Prefix.of_ok Err.invalidArgument bounds same (by decide : 10 < 2 ^ 64)
      (by unfold retireEntry Handler.signedEntry at run; exact run)).2
  obtain ⟨count, a, b, saw, _, sat, read, _, _, _, _, wrote, _, took⟩ :=
    Handler.accepted_signed (n := Start.count) retireChecks (call := Seed.Shortfall.destroy)
      (when_ := fun a _ _ => a.coins != 0) (dupErr := Err.invalidArgument) (owned := rfl)
      (unsigned := fun _ _ _ => rfl) (retireSafe _) (retireBounded _) retireSized bounds called
  let x := Query.trailingInputs c ms sg ix pid (prefixIndex 10 count) 10
  let writes := [(x.key Start.config, ((retireChecks c.slot).fields 0 a c.slot b).words),
    (x.key Seed.Shortfall.pool, ((retireChecks c.slot).fields 1 a c.slot b).words)]
  have records : ∀ p ∈ writes, ∃ r, c.accts p.1 = some r ∧ ¬ GovernanceWidth r := by
    intro p mem
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact rewardRecordFrame saw (sat _ (List.Mem.head _)) rfl (size := 392) rfl (by decide)
    · exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
        rfl (size := Spot.Pool.size) rfl (by decide)
  apply projectRewardFrame live
  by_cases yes : (a.coins != 0) = true
  · have keys := saw.keys
    have unique : (List.ofFn x.key).Nodup := keys ▸ apart.unique
    have different := seedDistinct (x := x) unique
    have token : x.key Start.token = splTokenProgId := retireToken read
    have accepted : AcceptedCall st.cpiHandler splTokenProgId (SplBurn.data a.coins)
        (SplBurn.accounts (x.key Seed.Shortfall.escrow) (x.key Seed.Shortfall.mint) (x.key Start.authority))
        pid writes c d := by
      rw [← token]
      exact took yes
    obtain ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩ := accepted
    have op : mem inv.dataPtr ∈ modelledTokenOps := by
      obtain ⟨_, _, _, shown⟩ := SplBurn.shown presents
      rw [shown.op]
      decide
    rw [policy.token_call presents.program op] at took₀
    have burned := SplBurn.burned presents
      (different Seed.Shortfall.escrow Seed.Shortfall.mint (by decide))
      (different Seed.Shortfall.mint Start.authority (by decide)) took₀ answered
    have untouched (i : Fin 10) (one : i ≠ Start.config) (two : i ≠ Seed.Shortfall.pool) :
        c₀.acctOrEmpty (x.key i) = c.acctOrEmpty (x.key i) := by
      refine wrote₀.others _ ?_
      change x.key i ∉ [x.key Start.config, x.key Seed.Shortfall.pool]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨different _ _ one, different _ _ two⟩
    rw [ite_eq_left yes] at wrote
    refine seedFrame (writes := writes) (passed := [x.key Seed.Shortfall.escrow, x.key Seed.Shortfall.mint])
      wrote records ?_
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [← untouched Seed.Shortfall.escrow (by decide) (by decide)]
      refine ⟨burned.sourceBytes.2.1, ?_⟩
      unfold GovernanceWidth
      rw [burned.source.2.1]
      decide
    · rw [← untouched Seed.Shortfall.mint (by decide) (by decide)]
      refine ⟨burned.mintBytes.2.1, ?_⟩
      unfold GovernanceWidth
      rw [burned.mintAccount.2]
      decide
  · rw [ite_eq_right yes] at wrote
    exact seedFrame (writes := writes) (passed := []) wrote records (fun _ h => nomatch h)

end Percolator.Futarchy.GovernanceBridge
