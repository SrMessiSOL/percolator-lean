import LeanSVM.Verify.UnwrapAccepted
import Percolator.Reward.Proofs.SettleEpochChecks
import Percolator.Verify.FutarchySeedFrames

/-!
# Settlement does not change the governance history

The funding branch retains COIN. A later settlement may call SPL Burn,
or UnwrapLamports on the inherited wrapped-native branch. The latter can
credit an account of arbitrary size, so its owner, data and nondecreasing
lamports are established separately.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerContract.Contract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.SplTransferAuto (splDelegateMem_frame)
open LeanSVM.Verify.SplTokenSpecs (memReadU64_eq_of_span)
open LeanSVM.Verify.SplMintTo (shows_of_bytes)
open Percolator Percolator.Reward Percolator.Reward.Handlers
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

-- Adapted from the private lemma in Percolator.Reward.Proofs.SettleEpochDestination.
/-- The data of a destination that the token program owns is not written by an `UnwrapLamports`. -/
private theorem unwrap_data {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (SplUnwrap.data amount)
        (SplUnwrap.accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (SplUnwrap.accounts src dst auth) c c')
    (owned : (c.acctOrEmpty dst).owner = splTokenProgId) :
    (c'.acctOrEmpty dst).data = (c.acctOrEmpty dst).data := by
  obtain ⟨s, d, a, h⟩ := SplUnwrap.shown at_
  obtain ⟨ready, writes⟩ := SplUnwrap.inverted at_ h differ other accepted
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have between := at_.disjoint srcMember dstMember keys
  have ss := at_.slots s srcMember
  have sd := at_.slots d dstMember
  have sHigh := ss.high
  have dHigh := sd.high
  have offset (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), this]
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have sData : s.dataPtr.toNat = s.lamportsPtr.toNat + 16 := by
    rw [ss.data, u64_add_toNat_noWrap (by omega), sixteen]
  have dData : d.dataPtr.toNat = d.lamportsPtr.toNat + 16 := by
    rw [sd.data, u64_add_toNat_noWrap (by omega), sixteen]
  have dLen : (d.lamportsPtr + 8).toNat = d.lamportsPtr.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), eight]
  have at64 : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := offset s.dataPtr 64 (by omega)
  have at72 : (s.dataPtr + 72).toNat = s.dataPtr.toNat + 72 := offset s.dataPtr 72 (by omega)
  have at121 : (s.dataPtr + 121).toNat = s.dataPtr.toNat + 121 := offset s.dataPtr 121 (by omega)
  -- nothing of the destination's slot after its lamports is written
  have untouched : ∀ x : UInt64, d.lamportsPtr.toNat + 8 ≤ x.toNat →
      x.toNat < d.lamportsPtr.toNat + 16 + d.dataLen.toNat → mem' x = mem x := fun x low high => by
    have out : x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 16 + 165 ≤ x.toNat := by omega
    rw [writes.frame x (fun inside => by
        unfold inSpan at inside
        omega) (fun inside => by
        unfold inSpan at inside
        omega) (fun inside => by
        unfold inSpan at inside
        omega)]
    refine splDelegateMem_frame (by omega) x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      omega
    · unfold inSpanNat at inside
      omega
  have now : CpiAccountSnapshot.of (c'.acctOrEmpty dst) = { cpiSnapshot mem' d with key := pubkeyToBytes dst } := by
    refine answered 1 _ d rfl (h.infos ▸ rfl) rfl owned ?_
    refine (memReadU64_eq_of_span (by omega) fun x inside => ?_).trans (at_.lengths d dstMember).symm
    unfold inSpan at inside
    exact untouched x (by omega) (by omega)
  unfold CpiAccountSnapshot.of cpiSnapshot at now
  injection now with _ _ _ data
  have shows := shows_of_bytes data.symm
  refine byteArray_ext_of_read_eq (shows.1.symm.trans h.dstAt.size) fun i lt => ?_
  have inside : i < d.dataLen.toNat := by
    rw [shows.1]
    exact lt
  rw [← shows.2.read i lt, ← h.dstAt.bytes.read i (h.dstAt.size ▸ inside)]
  have at_i := offset d.dataPtr i (by omega)
  exact untouched _ (by omega) (by omega)

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

private noncomputable abbrev awardSigner : PdaSigner (Fin 6) :=
  (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff).signer
    ⟨fun _ => systemProgId, fun _ => ⟨systemProgId, systemProgId, 0, .empty, false⟩,
      fun _ => false, fun _ => false, .empty, systemProgId, []⟩

private noncomputable abbrev awardChecks (now : UInt64) :
    DslMultiWrite.VerifiedHandlerN 2 (Fin 6) 1 Seed.Closing Seed.Award :=
  (Seed.awardHandler awardSigner now).toVerifiedHandlerN

private theorem awardSafe (t : UInt64) : (awardChecks t).toUpdateN.Safe := by
  dsl_safe Seed.awardHandler awardSigner t

private theorem awardBounded (t : UInt64) : (awardChecks t).toUpdateN.Bounded := by
  dsl_bounded Seed.awardHandler awardSigner t

private def awardCall : BoundCpiSpecExt (Fin 6) Seed.Closing Seed.Award :=
  .unsigned (.account Settle.token) Settle.token 256 16
    (fun a t b => burnCall.data a.auction t b.outcome)
    (fun a t b => burnCall.entries a.auction t b.outcome)

private theorem awardSized : Handler.WellSized awardCall := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [awardCall, burnCall, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private def burns (a : Seed.Closing) (_ : UInt64) (_ : Seed.Award) : Bool :=
  if a.matched >= a.goal then a.auction.total != 0 else false

private noncomputable abbrev awardEntry : Ptr → SolanaM Unit :=
  Handler.signedEntry (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff)
    awardChecks awardCall burns Err.invalidArgument

private theorem awardRow : Seed.settleAuction =
    CheckedDispatch.exactly Percolator.Reward.Handlers.Settle.count awardEntry Err.invalidArgument := by
  have row : Seed.settleAuction = CheckedDispatch.exactly Percolator.Reward.Handlers.Settle.count
      (Handler.entryPda (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff)
        Seed.awardHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row]
  have same : Seed.awardHandler = (fun signer now =>
      ({ awardChecks now with
        after := fun a t b p => if burns a t b then awardCall.toAfterSigned signer a t b p else pure () } :
        Handler 2 (Fin 6) 1 Seed.Closing Seed.Award)) := by
    funext signer now
    change Handler.mk (awardChecks now) (Seed.awardHandler signer now).after = Handler.mk (awardChecks now) _
    congr 1
    funext a t b p
    by_cases yes : a.matched ≥ a.goal
    · simp only [Seed.awardHandler, burns, yes, ↓reduceIte, settleEpoch]
      try rfl
    · simp only [Seed.awardHandler, burns, yes, ↓reduceIte, Bool.false_eq_true]
  rw [same]
  rfl

private theorem awardToken {t : UInt64} {x : Query.Inputs (Fin 6)} {a : Seed.Closing}
    (read : (awardChecks t).read.eval x = .ok a) : x.key Settle.token = splTokenProgId := by
  change (Seed.awardHandler awardSigner t).read.eval x = .ok a at read
  dsl_unpack Seed.awardHandler at read
  obtain ⟨v, settled, _⟩ := read
  exact (Reward.Proofs.SettleEpoch.checked settled).token

private theorem awardBytes {t : UInt64} {a : Seed.Closing} {b : Seed.Award}
    (computed : ((awardChecks t).compute a t).eval = .ok b) :
    (awardCall.data a t b).toBytes = if a.auction.sol then SplUnwrap.data a.auction.total
      else SplBurn.data a.auction.total ++ [0] := by
  change (Seed.awardPlan a t).eval = .ok b at computed
  simp only [Seed.awardPlan, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure] at computed
  obtain ⟨first, plan, _, _, _, _, _, _, rfl⟩ := computed
  exact (Reward.Proofs.SettleEpoch.priced plan).bytes

private def ledgerFrameAt (pid : Pubkey) (c d : Chain) (j : Pubkey) : Prop :=
  Visible pid (c.acctOrEmpty j) ∨ Visible pid (d.acctOrEmpty j) →
    (c.acctOrEmpty j).lamports ≠ 0 ∧ (d.acctOrEmpty j).lamports ≠ 0 ∧
    (d.acctOrEmpty j).owner = (c.acctOrEmpty j).owner ∧ (d.acctOrEmpty j).data = (c.acctOrEmpty j).data

private theorem hiddenWidth {a : ChainAcct} (hidden : ¬ GovernanceWidth a) : ¬ Visible pid a := by
  intro seen
  apply hidden
  unfold GovernanceWidth
  rcases seen.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide

private theorem sizedAt {j : Pubkey} {n : Nat}
    (old : (c.acctOrEmpty j).data.size = n)
    (new : (d.acctOrEmpty j).data.size = (c.acctOrEmpty j).data.size)
    (small : UInt64.ofNat n ≠ 88 ∧ UInt64.ofNat n ≠ 144) :
    ledgerFrameAt pid c d j := by
  intro seen
  rcases seen with was | now
  · exact (hiddenWidth (by unfold GovernanceWidth; rw [old]; exact not_or.mpr small) was).elim
  · exact (hiddenWidth (by unfold GovernanceWidth; rw [new, old]; exact not_or.mpr small) now).elim

private theorem keptAt {j : Pubkey} (live : Funded pid c)
    (owner : (d.acctOrEmpty j).owner = (c.acctOrEmpty j).owner)
    (data : (d.acctOrEmpty j).data = (c.acctOrEmpty j).data)
    (more : (c.acctOrEmpty j).lamports.toNat ≤ (d.acctOrEmpty j).lamports.toNat) :
    ledgerFrameAt pid c d j := by
  intro seen
  have was : Visible pid (c.acctOrEmpty j) := by
    rcases seen with was | now
    · exact was
    unfold Visible at now
    rw [owner, data] at now
    exact now
  have prior := live j was
  refine ⟨prior, ?_, owner, data⟩
  intro zero
  rw [zero, UInt64.toNat_zero] at more
  exact prior (UInt64.toNat_inj.mp (Nat.le_zero.mp more))

private theorem projectAwardFrame {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    (live : Funded pid c) (wrote : WroteBut c d pid writes passed)
    (records : ∀ p ∈ writes, ∃ a, c.accts p.1 = some a ∧ ¬ GovernanceWidth a)
    (tokens : ∀ j ∈ passed, ledgerFrameAt pid c d j) :
    Funded pid d ∧ project pid c = project pid d := by
  apply preserveProjection
  intro j
  by_cases sent : j ∈ passed
  · exact tokens j sent
  by_cases written : j ∈ writes.map Prod.fst
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp written
    obtain ⟨a, got, hidden⟩ := records p mem
    have now := wrote.written p mem sent a got
    intro seen
    have before : c.acctOrEmpty p.1 = a := by simp only [Chain.acctOrEmpty, got]
    rw [before] at seen
    rcases seen with was | left
    · exact (hiddenWidth hidden was).elim
    have avoid : ¬ GovernanceWidth (d.acctOrEmpty p.1) := by
      simp only [GovernanceWidth, Chain.acctOrEmpty, now, TypedRecord.afterWrites_eq,
        DslLifecycle.applyWordsBytes_size]
      exact hidden
    exact (hiddenWidth avoid left).elim
  rw [wrote.others j written sent]
  intro seen
  have funded := live j (seen.elim id id)
  exact ⟨funded, funded, rfl, rfl⟩

theorem projectAward (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.settleAuction c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  rw [awardRow] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := inner
  have linked : RanLinked st.linkedCalleeProgs st.cpiHandler awardEntry c ms sg ix pid d calls :=
    ⟨st, post, rfl, rfl, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked,
      run, after, recorded⟩
  have apart : StrictInput.Prefix 6 c ms sg ix pid := by
    exact (HandlerContract.StrictInput.Prefix.of_ok Err.invalidArgument bounds same (by decide : 6 < 2 ^ 64)
      (by unfold awardEntry Handler.signedEntry at run; exact run)).2
  obtain ⟨count, a, b, saw, _, sat, read, computed, _, _, _, wrote, _, took⟩ :=
    Handler.accepted_signed (n := Percolator.Reward.Handlers.Settle.count) awardChecks (call := awardCall)
      (when_ := burns) (dupErr := Err.invalidArgument) (owned := rfl)
      (unsigned := fun _ _ _ => rfl) (awardSafe _) (awardBounded _) awardSized bounds linked.ranWith
  let x := Query.trailingInputs c ms sg ix pid (prefixIndex 6 count) 6
  let writes := [(x.key Settle.config, ((awardChecks c.slot).fields 0 a c.slot b).words),
    (x.key Settle.epoch, ((awardChecks c.slot).fields 1 a c.slot b).words)]
  have records : ∀ p ∈ writes, ∃ r, c.accts p.1 = some r ∧ ¬ GovernanceWidth r := by
    intro p mem
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact rewardRecordFrame saw (sat _ (List.Mem.head _)) rfl (size := 392) rfl (by decide)
    · exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
        rfl (size := 96) rfl (by decide)
  by_cases yes : burns a c.slot b = true
  · have keys := saw.keys
    have unique : (List.ofFn x.key).Nodup := keys ▸ apart.unique
    have different := seedDistinct (x := x) unique
    have token : x.key Settle.token = splTokenProgId := awardToken read
    have active : x.key awardCall.progSlot = splTokenProgId := token
    have accepted : AcceptedCall st.cpiHandler splTokenProgId (awardCall.data a c.slot b).toBytes
        (SplBurn.accounts (x.key Settle.escrow) (x.key Settle.burnTo) (x.key Settle.authority))
        pid writes c d := by
      rw [← token]
      exact took yes
    obtain ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩ := accepted
    have untouched {mid : Chain} (written : Wrote c mid pid writes)
        (i : Fin 6) (one : i ≠ Settle.config) (two : i ≠ Settle.epoch) :
        mid.acctOrEmpty (x.key i) = c.acctOrEmpty (x.key i) := by
      refine written.others _ ?_
      change x.key i ∉ [x.key Settle.config, x.key Settle.epoch]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨different _ _ one, different _ _ two⟩
    have src := untouched wrote₀ Settle.escrow (by decide) (by decide)
    have dst := untouched wrote₀ Settle.burnTo (by decide) (by decide)
    have dstNe := different Settle.escrow Settle.burnTo (by decide)
    have authNe := different Settle.burnTo Settle.authority (by decide)
    rw [ite_eq_left yes] at wrote
    refine projectAwardFrame (writes := writes) (passed := [x.key Settle.escrow, x.key Settle.burnTo])
      live wrote records ?_
    intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have bytes := awardBytes computed
    rw [bytes] at presents
    cases sol : a.auction.sol with
    | false =>
      rw [ite_eq_right (by rw [sol]; decide)] at presents
      have op : mem inv.dataPtr ∈ modelledTokenOps := by
        obtain ⟨_, _, _, shown⟩ := SplBurn.shown_trailing presents
        rw [shown.op]
        decide
      rw [policy.token_call presents.program op] at took₀
      have burned := SplBurn.burned_trailing presents dstNe authNe took₀ answered
      rcases member with rfl | rfl
      · exact sizedAt (n := 165) (by rw [← src]; exact burned.source.2.1)
          (by rw [← src]; exact burned.sourceBytes.2.1) (by decide)
      · exact sizedAt (n := 82) (by rw [← dst]; exact burned.mintAccount.2)
          (by rw [← dst]; exact burned.mintBytes.2.1) (by decide)
    | true =>
      rw [ite_eq_left sol] at presents
      have op : mem inv.dataPtr ∈ modelledTokenOps := by
        obtain ⟨_, _, _, shown⟩ := SplUnwrap.shown presents
        rw [shown.op]
        decide
      rw [policy.token_call presents.program op] at took₀
      have burned := SplUnwrap.unwrapped presents dstNe authNe took₀ answered
      rcases member with rfl | rfl
      · exact sizedAt (n := 165) (by rw [← src]; exact burned.source.2.1)
          (by rw [← src]; exact burned.sourceBytes.2.1) (by decide)
      by_cases own : (c₀.acctOrEmpty (x.key Settle.burnTo)).owner = splTokenProgId
      · apply keptAt live
        · rw [← dst, own]
          exact burned.stays own
        · rw [← dst]
          exact unwrap_data presents dstNe authNe took₀ answered own
        · rw [← dst, burned.arrived own]
          exact Nat.le_add_right _ _
      · obtain ⟨mid, written, kept, grew⟩ := Handler.kept_signed (n := Percolator.Reward.Handlers.Settle.count) awardChecks
          (call := awardCall) (when_ := burns) (dupErr := Err.invalidArgument)
          (owned := rfl) (unsigned := fun _ _ _ => rfl) (awardSafe _) (awardBounded _) awardSized
          rfl bounds linked count read computed yes (by exact active.symm ▸ unlinked.1)
        have held := untouched written Settle.burnTo (by decide) (by decide)
        have foreign : (mid.acctOrEmpty (x.key Settle.burnTo)).owner ≠ x.key awardCall.progSlot := by
          rw [active, held, ← dst]
          exact own
        obtain ⟨_, eq⟩ := kept (x.key Settle.burnTo, true, false)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl foreign
        have model : ModelledInstruction (x.key awardCall.progSlot) (awardCall.data a c.slot b).toBytes := by
          rw [active, bytes, ite_eq_left sol]
          exact .inr ⟨rfl, 45, by decide, rfl⟩
        have more := grew model (x.key Settle.burnTo, true, false)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl foreign
        rw [held] at more
        refine keptAt live ?_ ?_ more
        · rw [eq, held]
        · rw [eq, held]
  · rw [ite_eq_right yes] at wrote
    exact projectAwardFrame (writes := writes) (passed := []) live wrote records (fun _ h => nomatch h)

end Percolator.Futarchy.GovernanceBridge
