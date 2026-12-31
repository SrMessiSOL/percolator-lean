import Percolator.Conditional.Proofs.ReachableKey
import Percolator.Conditional.Proofs.Shared
import Percolator.Conditional.Proofs.Collect
import Percolator.Conditional.Proofs.Custody
import Percolator.Reward.Proofs.HistoryBlank

/-! # Ordinary Reward instructions preserve the governor's records

The first five rows run Reward's dispatcher on the very same serialized
input. Use its account proofs on the committed chain, before reaping.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.ReachableReward
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Conditional.Proofs.ReachableFrame Percolator.Conditional.Proofs.ReachableKey
open Percolator.Reward.Proofs.History

private theorem sharedRow {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok)
    (notSystem : d.pid ≠ systemProgId) (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c)
    (listed : op ∈ ([0, 1, 2, 3, 4] : List UInt8))
    (reward : ∀ a : Attempt Percolator.Reward.Handlers.dispatch op n, a.ok →
      a.pid ≠ systemProgId → a.pid ≠ splTokenProgId → Linked a.pid a.c → Change a.pid a.c a.committed) :
    Change d.pid d.c d.committed := by
  let a : Attempt Percolator.Reward.Handlers.dispatch op n :=
    ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, d.enough, d.fits, d.opcode,
      d.policy, d.unlinked⟩
  obtain ⟨post, run, accepted⟩ := ok
  have routed : Percolator.Reward.Handlers.dispatch ACC_MEM_LO a.start = .ok () post :=
    (d.at_start (Shared.ordinary op listed)).symm.trans run
  have result : d.committed = a.committed := by
    unfold Attempt.committed
    rw [d.result_of_run run accepted, a.result_of_run routed accepted] <;> rfl
  rw [result]
  exact reward a ⟨post, routed, accepted⟩ notSystem notToken links

private theorem sizeAt {a b : ChainAcct} {n : Nat} (eq : a = b) (sz : b.data.size = n) :
    a.data.size = n := (congrArg (fun x : ChainAcct => x.data.size) eq).trans sz

/-- Reward's frame on a key outside the written records. -/
private theorem rest {gov : Pubkey} {c m : Chain} (links : Linked gov c) (k : Pubkey)
    (blank : (c.acctOrEmpty k).owner ≠ gov → (m.acctOrEmpty k).owner = gov →
      byteArrayReadU32 (m.acctOrEmpty k).data 0 = 0)
    (kept : (c.acctOrEmpty k).owner = gov → Only c m k) : Frame gov c m k := by
  by_cases own : (c.acctOrEmpty k).owner = gov
  · obtain ⟨l, more, eq⟩ := kept own
    refine stable links ((congrArg ChainAcct.data eq).trans rfl) ((congrArg ChainAcct.owner eq).trans rfl) ?_
    intro live zero
    have empty : l = 0 := (congrArg ChainAcct.lamports eq).symm.trans zero
    rw [empty] at more
    exact live (UInt64.toNat_inj.mp (Nat.le_zero.mp more))
  by_cases now : (m.acctOrEmpty k).owner = gov
  · have head := blank own now
    apply outside (fun h => own h.2.1) (fun h => own h.2.1)
    · exact fun h => (by decide : (0 : UInt32) ≠ Percolator.Incentives.PROPOSAL) (head.symm.trans h.2.2)
    · intro _ _
      rw [head]
      decide
  exact foreign own now

/-- The caller left this key untouched. The callee cannot debit it or hand
    over a prefilled record. No global invariant on the intermediate state is needed. -/
theorem through {gov : Pubkey} {c m mid : Chain} (links : Linked gov c) (k : Pubkey)
    (outside : mid.acctOrEmpty k = c.acctOrEmpty k) (ours : OursKept gov mid m)
    (zero : GivenZero gov mid m) : Frame gov c m k := by
  apply rest links k
  · intro before after
    refine marker_zero fun i inside small => ?_
    have byte := zero k (outside.symm ▸ before) after i inside small
    unfold byteArrayRead
    rw [dite_eq_left inside]
    exact (getElem!_pos (m.acctOrEmpty k).data.data i inside).symm.trans byte
  · intro own
    obtain ⟨eq, more⟩ := ours k (outside.symm ▸ own)
    rw [outside] at eq more
    exact ⟨_, UInt64.le_iff_toNat_le.mp more, eq⟩

private theorem init (d : Percolator.Reward.Audit.InitReward.Call) (ok : d.ok)
    (_ : d.pid ≠ systemProgId) (_ : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) :
    Change d.pid d.c d.committed := by
  apply frame links
  intro k
  by_cases is : k = d.config.key
  · subst k
    have before := (Percolator.Reward.Proofs.InitReward.onlyIf d ok).config.2.2.2.1
    obtain ⟨bump, _, bytes⟩ := Percolator.Reward.Proofs.InitReward.configRecords d ok
    have after := (init_record d ok bump bytes).1.2.2.1
    exact sized before after (by decide) (by decide) (by decide) (by decide) (by decide)
  exact same links ((Percolator.Reward.Proofs.InitReward.nothingElseChanges d ok).2.1 k
    fun member => is (List.mem_singleton.mp member))

open Percolator.Reward.Proofs Percolator.Reward.Handlers in
private theorem start (d : Percolator.Reward.Audit.StartEpoch.Call) (ok : d.ok)
    (_ : d.pid ≠ systemProgId) (_ : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) :
    Change d.pid d.c d.committed := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  apply frame links
  intro k
  by_cases config : k = d.config.key
  · subst k
    have new := changes.2.2.1
    have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok new.1).symm
    exact sized allowed.config.1.2.2.1 (sizeAt now new.2.2.1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases epoch : k = d.epoch.key
  · subst k
    have new := (StartEpoch.opensTheNextEpoch d ok).2
    have now : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok new.1).symm
    exact sized allowed.blank.2.2.1 (sizeAt now new.2.2.1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases noClaim : d.claim = 0
  · refine same links (changes.2.2.2.2 k ?_)
    simp [noClaim, config, epoch]
  have live : d.live := by
    by_cases paid : d.live
    · exact paid
    exact absurd (show d.claim = 0 from ite_eq_right paid) noClaim
  have other : d.core.key ≠ d.pid := fun self =>
    (links.ext d.market.key (live.1.trans self) (.inl live.2.1)).1 live.2.2.1
  obtain ⟨x, a, b, r⟩ := StartEpoch.ran d ok
  have routed : RanCalling startEpochEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, mem, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [StartEpoch.dispatch_eq d.fits mem d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, mem, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨-, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling StartEpoch.startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rw [← show handleStartEpoch = StartEpoch.startEntry from funext StartEpoch.handle_eq]
    exact inner
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_ours (fun _ => StartEpoch.startChecks)
    (fun _ => StartEpoch.start_safe _)
    (fun _ => StartEpoch.start_bounded _) StartEpoch.claim_sized (unsigned := fun _ _ _ => rfl) d.fits called
  have inputs := r.isInputs count
  have program : x.key claimCall.progSlot = d.core.key := r.named.core
  obtain ⟨⟨mid, wrote, ours, zero⟩, -⟩ := kept (inputs ▸ program.symm ▸ other)
  refine through links k (wrote.others k ?_) ours zero
  intro listed
  obtain ⟨p, member, is⟩ := List.mem_map.mp listed
  obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).mp member
  rw [← inputs] at is
  revert is
  match i with
  | 0 => exact fun h => config (h.symm.trans r.named.config)
  | 1 => exact fun h => epoch (h.symm.trans r.named.epoch)

private theorem bid (d : Percolator.Reward.Audit.SubmitBid.Call) (ok : d.ok)
    (_ : d.pid ≠ systemProgId) (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) :
    Change d.pid d.c d.committed := by
  have allowed := Percolator.Reward.Proofs.SubmitBid.onlyIf.1 d ok
  have counts := Percolator.Reward.Proofs.SubmitBid.countsTheBid d ok
  apply frame links
  intro k
  by_cases epoch : k = d.epoch.key
  · subst k
    have new := counts.2.2.2.2.2
    have now : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok new.1).symm
    exact sized allowed.epoch.1.2.2.1 (sizeAt now new.2.2.1) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases receipt : k = d.receipt.key
  · subst k
    have before : (d.c.acctOrEmpty d.receipt.key).data.size = Percolator.Reward.Rec.Bid.size.toNat := by
      rcases allowed.receipt with h | h
      · exact h.1.2.2.1
      · exact h.1.2.2.1
    have new := counts.2.2.1
    have now : d.committed.acctOrEmpty d.receipt.key = d.receipt.new := (d.after_survivor ok new.1).symm
    exact sized before (sizeAt now new.2.2.1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact rest links k (bid_blank d ok k) fun own => bid_rest d ok notToken k own epoch receipt

private theorem settle (d : Percolator.Reward.Audit.SettleEpoch.Call) (ok : d.ok)
    (_ : d.pid ≠ systemProgId) (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) :
    Change d.pid d.c d.committed := by
  have allowed := Percolator.Reward.Proofs.SettleEpoch.onlyIf d ok
  apply frame links
  intro k
  by_cases config : k = d.config.key
  · subst k
    have new := (Percolator.Reward.Proofs.SettleEpoch.nothingElseChanges d ok).2.2.1
    have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok new.1).symm
    exact sized allowed.config.1.2.2.1 (sizeAt now new.2.2.1) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases epoch : k = d.epoch.key
  · subst k
    have new := (Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch d ok).2.2
    have now : d.committed.acctOrEmpty d.epoch.key = d.epoch.new := (d.after_survivor ok new.1).symm
    exact sized allowed.epoch.1.2.2.1 (sizeAt now new.2.2.1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact rest links k (settle_blank d ok k) fun own => settle_rest d ok notToken k own config epoch

private theorem claim (d : Percolator.Reward.Audit.ClaimQuote.Call) (ok : d.ok)
    (_ : d.pid ≠ systemProgId) (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) :
    Change d.pid d.c d.committed := by
  have allowed := Percolator.Reward.Proofs.ClaimQuote.onlyIf.1 d ok
  apply frame links
  intro k
  by_cases config : k = d.config.key
  · subst k
    have new := (Percolator.Reward.Proofs.ClaimQuote.owesLess d ok).2.2
    have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok new.1).symm
    exact sized allowed.config.2.2.1 (sizeAt now new.2.2.1) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases receipt : k = d.receipt.key
  · subst k
    have closed := (Percolator.Reward.Proofs.ClaimQuote.closesTheReceipt d ok).1
    exact sized allowed.receipt.1.2.2.1 closed.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact rest links k (claim_blank d ok k) fun own => claim_rest d ok notToken k own config receipt

theorem op0 (d : Attempt dispatch 0 10) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  sharedRow d ok notSystem notToken links (by decide) init

theorem op1 (d : Attempt dispatch 1 10) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  sharedRow d ok notSystem notToken links (by decide) start

theorem op2 (d : Attempt dispatch 2 7) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  sharedRow d ok notSystem notToken links (by decide) bid

theorem op3 (d : Attempt dispatch 3 6) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  sharedRow d ok notSystem notToken links (by decide) settle

theorem op4 (d : Attempt dispatch 4 9) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  sharedRow d ok notSystem notToken links (by decide) claim

private theorem committedSize {op : UInt8} {n z : Nat} {R : Type}
    (d : Attempt dispatch op n) (ok : d.ok) (i : Fin n) (read : ByteArray → R)
    (before : (d.c.acctOrEmpty (d.key i)).data.size = z) (only : (d.account i read).OnlyDataChanges) :
    (d.committed.acctOrEmpty (d.key i)).data.size = z := by
  have eq : d.after.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := (d.after.acctOrEmpty (d.key i)).data } := only.2.1
  have live : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by
    rw [eq]
    exact only.1
  rw [← d.after_survivor ok live]
  exact only.2.2.trans before

section
open Percolator.Reward.Handlers Percolator.Reward.Handlers.Start
open Percolator.Reward.Rec (Reward)
open Percolator.Reward.Proofs.StartEpoch (checked claim_sized Live)
open Percolator.Conditional.Audit.Collect

/-- Collect always claims a positive accrual from a live Core market. -/
theorem op5 (d : Call) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨v, r, read, positive, _, _, _, _, written⟩ := Collect.effect d ok
  obtain ⟨n, distinct, _, specs, _⟩ := Collect.onlyIf.2 d ok
  apply frame links
  intro k
  by_cases here : k = d.key config
  · subst k
    have record : IsRecord (d.c.acctOrEmpty (d.key config)) d.pid Reward.size Reward.marker :=
      ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
        (specs _ (List.Mem.head _))).2.2
    have aside : d.key config ∉ Handler.passedTo d.inputs (some claimCall) v d.c.slot r := by
      change d.key config ∉ [d.key dex, d.key market, d.key quoteVault, d.key dexVault]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide),
        d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
    have only := d.onlyData ok written (i := config) (.head _) aside record.1 Reward.readBytes
    exact sized record.2.2.1 (committedSize d ok config Reward.readBytes record.2.2.1 only)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have small : (d.c.acctOrEmpty (d.key market)).data.size < 2 ^ 64 := by
    have h := d.fits.2.1 (d.metas[market.val]'(Nat.lt_of_lt_of_le market.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have live : Live d.inputs := by
    by_cases paid : Live d.inputs
    · exact paid
    have amount := (checked read small).claim
    rw [ite_eq_right paid] at amount
    rw [amount] at positive
    exact absurd positive (by decide)
  have other : d.inputs.key claimCall.progSlot ≠ d.pid := fun self =>
    (links.ext (d.key market) (live.1.trans self) (.inl live.2.1)).1 live.2.2.1
  let s := gate.signer d.inputs
  obtain ⟨_, inner⟩ := RanCalling.exactly d.fits (d.ran_routed (Program.routes (Collect.row s)) ok) (by decide)
  obtain ⟨_, _, _, _, _, kept⟩ := Handler.ran_signed_ours (fun _ => Collect.checks s)
    (authority := gate) (call := claimCall) (when_ := Collect.always) (dupErr := Err.invalidArgument)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (fun _ => Collect.safe s _)
    (fun _ => Reads.collectBounded s _) claim_sized d.fits inner
  obtain ⟨⟨mid, wrote, ours, zero⟩, _⟩ := kept other
  refine through links k (wrote.others k ?_) ours zero
  change k ∉ [d.key config]
  exact fun listed => here (List.mem_singleton.mp listed)
end

section
open LeanSVM.Verify.CheckedDispatch
open Percolator.Conditional.Custody.Move Percolator.Conditional.Audit.Custody
open Percolator.Conditional.Proofs.CustodyMove

/-- A collateral instruction writes one position and transfers between
    two SPL accounts. The transfer preserves the owner of both accounts. -/
private theorem collateral {op : UInt8} {coin out : Bool} (d : Call op) (ok : d.ok)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c)
    (effect : Effect op coin out)
    (row : (op, exactly count (Handler.entryPda gate (move op coin out) Err.invalidArgument)
      Err.invalidArgument) ∈ rows)
    (bound : ∀ s t, (move op coin out s t).toUpdateN.Bounded) : Change d.pid d.c d.committed := by
  obtain ⟨_, _, changes, only, amount, paid⟩ := effect.2 d ok
  apply frame links
  intro k
  by_cases here : k = d.key position
  · subst k
    obtain ⟨_, _, _, specs, _⟩ :=
      CustodyTransfer.sent d (move op coin out) (instruction out) (Program.routes row)
        (fun s => safe _ _ _ s _) (fun s => bound s _)
        (by intro s v r p; cases out <;> rfl) (by cases out <;> rfl) (by cases out <;> decide)
        (by intro s i; change position ≠ _ ∧ position ≠ _; cases out <;> decide) ok
    have record : IsRecord (trader d).old d.pid Position.size Position.marker :=
      ((d.sat_record position (Position.account {writable := true}) (size := Position.size)
        (marker := Position.marker) rfl rfl rfl rfl (by decide)).mp (specs _ (.head _))).2.2
    exact sized record.2.2.1 (committedSize d ok position Position.readBytes record.2.2.1 only)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases src : k = d.key (source out)
  · subst k
    have owner := paid.moved.source.1
    exact foreign (fun h => notToken (h.symm.trans owner))
      (fun h => notToken ((h.symm.trans paid.moved.sourceBytes.1).trans owner))
  by_cases dst : k = d.key (destination out)
  · subst k
    have owner := paid.moved.destination.1
    exact foreign (fun h => notToken (h.symm.trans owner))
      (fun h => notToken ((h.symm.trans paid.moved.destinationBytes.1).trans owner))
  refine same links (changes k ?_)
  cases out
  · exact fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim here (fun pair => pair.elim src dst)
  · exact fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim here (fun pair => pair.elim dst src)

theorem op11 (d : Call 11) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  collateral d ok notToken links Custody.deposits.1 Custody.depositQuoteRow Reads.depositQuoteBounded

theorem op12 (d : Call 12) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  collateral d ok notToken links Custody.deposits.2 Custody.depositCoinRow Reads.depositCoinBounded

theorem op13 (d : Call 13) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  collateral d ok notToken links Custody.withdrawals.1 Custody.withdrawQuoteRow Reads.withdrawQuoteBounded

theorem op14 (d : Call 14) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed :=
  collateral d ok notToken links Custody.withdrawals.2 Custody.withdrawCoinRow Reads.withdrawCoinBounded
end

end Percolator.Conditional.Proofs.ReachableReward
