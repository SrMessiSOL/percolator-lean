import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TypedRecordLemmas
import Percolator.Verify.FutarchyUsedOnce

/-!
# Governance preservation across Reward token transfers

The widened configuration, epoch, bid receipt and SPL token accounts
all have sizes different from both governance layouts. A receipt closure
can also credit lamports to a governance key. The last step therefore
preserves the owner's records even if the recipient itself is visible.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch Percolator.Reward.Handlers

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {c d e : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

/-- A necessary size test, usable directly with the checked 64-bit account specs. -/
def GovernanceWidth (a : ChainAcct) : Prop :=
  UInt64.ofNat a.data.size = 88 ∨ UInt64.ofNat a.data.size = 144

private theorem visibleWidth {a : ChainAcct} (visible : Visible pid a) : GovernanceWidth a := by
  unfold GovernanceWidth
  rcases visible.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide

/-- The token call and handler writes leave the size of each account fixed
    and preserve all potential governance accounts byte for byte. -/
def RewardFrame (c d : Chain) : Prop :=
  ∀ k, (d.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size ∧
    (GovernanceWidth (c.acctOrEmpty k) → d.acctOrEmpty k = c.acctOrEmpty k)

theorem rewardRecordFrame {n : Nat} {x : Query.Inputs (Fin n)} {spec : AccountSpec (Fin n)}
    {i : Fin n} {size : UInt64} (saw : Saw x c ms sg ix pid) (sat : spec.Sat x i)
    (owner : spec.owner = .program) (width : spec.exactSize = some size)
    (disjoint : size ≠ 88 ∧ size ≠ 144) :
    ∃ a, c.accts (x.key i) = some a ∧ ¬ GovernanceWidth a := by
  obtain ⟨a, got, eq, _⟩ := saw.account sat owner
  have actual := sat.exactSize size width
  rw [eq] at actual
  refine ⟨a, got, ?_⟩
  unfold GovernanceWidth
  rw [actual]
  exact not_or.mpr disjoint

theorem rewardFrame {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    (wrote : WroteBut c d pid writes passed)
    (records : ∀ p ∈ writes, ∃ a, c.accts p.1 = some a ∧ ¬ GovernanceWidth a)
    (tokens : ∀ j ∈ passed, (c.acctOrEmpty j).data.size = 165 ∧ (d.acctOrEmpty j).data.size = 165) :
    RewardFrame c d := by
  intro j
  by_cases sent : j ∈ passed
  · obtain ⟨old, new⟩ := tokens j sent
    refine ⟨new.trans old.symm, fun seen => False.elim ?_⟩
    unfold GovernanceWidth at seen
    rw [old] at seen
    exact absurd seen (by decide)
  by_cases written : j ∈ writes.map Prod.fst
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp written
    obtain ⟨a, got, hidden⟩ := records p mem
    have now := wrote.written p mem sent a got
    have old : c.acctOrEmpty p.1 = a := by simp only [Chain.acctOrEmpty, got]
    refine ⟨?_, fun seen => (hidden (old ▸ seen)).elim⟩
    simp only [Chain.acctOrEmpty, got, now, TypedRecord.afterWrites_eq, DslLifecycle.applyWordsBytes_size]
  rw [wrote.others j written sent]
  exact ⟨rfl, fun _ => rfl⟩

theorem projectRewardFrame (live : Funded pid c) (frame : RewardFrame c d) :
    Funded pid d ∧ project pid c = project pid d := by
  apply preserveProjection
  intro j seen
  obtain ⟨size, kept⟩ := frame j
  have width : GovernanceWidth (c.acctOrEmpty j) := by
    rcases seen with was | now
    · exact visibleWidth was
    have wide := visibleWidth now
    unfold GovernanceWidth at wide ⊢
    rw [size] at wide
    exact wide
  rw [kept width] at seen ⊢
  have funded := live j (seen.elim id id)
  exact ⟨funded, funded, rfl, rfl⟩

private theorem closeReceipt {receipt bidder : Pubkey} (live : Funded pid c)
    (frame : RewardFrame c e) (hidden : ¬ GovernanceWidth (c.acctOrEmpty receipt))
    (closed : Handler.ClosedInto c e d receipt bidder) :
    Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨funded, first⟩ := projectRewardFrame live frame
  have limit : ∀ j, Handler.InLimit c e j := by
    intro j
    unfold Handler.InLimit
    rw [(frame j).1]
    exact Nat.le_add_right _ _
  suffices Funded pid d ∧ project pid e = project pid d from ⟨this.1, first.trans this.2⟩
  apply preserveProjection
  intro j seen
  by_cases gone : j = receipt
  · subst j
    rcases seen with was | now
    · have wide := visibleWidth was
      unfold GovernanceWidth at hidden wide
      rw [(frame receipt).1] at wide
      exact absurd wide hidden
    have wide := visibleWidth now
    simp only [GovernanceWidth, Chain.acctOrEmpty, closed.gone] at wide
    exact absurd wide (by decide)
  by_cases credited : j = bidder
  · subst j
    have same := closed.dest (limit bidder)
    rw [same] at seen
    have before := funded bidder (seen.elim id fun h => h)
    have after : (d.acctOrEmpty bidder).lamports ≠ 0 := by
      intro zero
      have no := closed.lamports
      rw [zero, UInt64.toNat_zero] at no
      exact before (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
    exact ⟨before, after, congrArg ChainAcct.owner same, congrArg ChainAcct.data same⟩
  have eq : d.acctOrEmpty j = e.acctOrEmpty j := by
    unfold Chain.acctOrEmpty
    rw [closed.others j gone credited (limit j)]
  rw [eq] at seen ⊢
  have prior := funded j (seen.elim id id)
  exact ⟨prior, prior, rfl, rfl⟩

/-- The production payout declaration with its enlarged configuration
    and before the receipt close. The close modifies only the last action. -/
@[inline] private def payoutCore (slot : UInt64) : Handler 2 (Fin 9) 1 ClaimRead ClaimPlan :=
  { claimQuote slot with specs := Seed.widen Claim.config (claimQuote slot).specs }

private theorem payoutSafe (slot : UInt64) : (payoutCore slot).toUpdateN.Safe := by
  dsl_safe payoutCore slot

private theorem payoutBounded (slot : UInt64) : (payoutCore slot).toUpdateN.Bounded := by
  dsl_bounded payoutCore slot

/-- A zero claim still closes its receipt. A positive claim also makes
    a checked transfer, with no change to a governance account's data. -/
theorem projectPayout (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.payout c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.payout = exactly Claim.count
      (Handler.entry (fun now => (payoutCore now).closes 1 Claim.bidder) getClockSlot Err.invalidArgument)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨mid, _, first, shut⟩ := Handler.ran_closes payoutCore 1 Claim.bidder (payoutSafe _) (payoutBounded _)
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩
    (by change Claim.receipt ≠ Claim.bidder
        decide) bounds inner (by decide)
  obtain ⟨count, a, b, saw, sat, _, _, _, done⟩ :=
    Handler.ran_transfer payoutCore (payoutSafe _) (payoutBounded _) (spl := claimTransfer)
      (when_ := fun _ _ b => b.pay != 0) (fun _ _ _ _ => rfl) bounds first (by decide)
      (by
        change ∀ i : Fin 2, (claimQuote 0).targets i ≠ Claim.vault ∧ (claimQuote 0).targets i ≠ Claim.bidderTok
        decide)
  let x := Query.trailingInputs c ms sg ix pid (prefixIndex 9 count) 9
  have config : ∃ a, c.accts (x.key Claim.config) = some a ∧ ¬ GovernanceWidth a :=
    rewardRecordFrame saw (sat _ (List.Mem.head _)) rfl (size := 392) rfl (by decide)
  have receipt : ∃ a, c.accts (x.key Claim.receipt) = some a ∧ ¬ GovernanceWidth a :=
    rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      rfl (size := 120) rfl (by decide)
  have records : ∀ p ∈ [(x.key Claim.config, (claimConfigWrites b).words), (x.key Claim.receipt, [])],
      ∃ a, c.accts p.1 = some a ∧ ¬ GovernanceWidth a := by
    intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact config
    · exact receipt
  refine closeReceipt live (e := mid) ?_ ?_ shut
  · dsimp only at done
    split at done
    · obtain ⟨_, moved, wrote⟩ := done.2.2 (eq_of_beq done.1)
      refine rewardFrame (writes := [(x.key Claim.config, (claimConfigWrites b).words),
        (x.key Claim.receipt, [])]) wrote records ?_
      intro k passed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at passed
      rcases passed with rfl | rfl
      · exact ⟨moved.source.2.1, moved.sourceBytes.2.1.trans moved.source.2.1⟩
      · exact ⟨moved.destination.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1⟩
    · exact rewardFrame (writes := [(x.key Claim.config, (claimConfigWrites b).words),
        (x.key Claim.receipt, [])]) done.2 records (fun _ h => nomatch h)
  · obtain ⟨a, got, hidden⟩ := receipt
    change ¬ GovernanceWidth (c.acctOrEmpty (x.key Claim.receipt))
    simp only [Chain.acctOrEmpty, got]
    exact hidden

end Percolator.Futarchy.GovernanceBridge
