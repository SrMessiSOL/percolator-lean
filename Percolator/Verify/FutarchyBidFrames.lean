import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransferAccepted
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.PromiseHandler
import Percolator.Reward.Proofs.SubmitBidChecks
import Percolator.Verify.FutarchyRewardFrames

/-!
# Bidding leaves the proposal ledger unchanged

The handler writes the epoch and receipt. Its sole external operation is
an accepted SPL transfer, with a classic token account at each end.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem bidTransferSized : Handler.WellSized bidTransfer := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [bidTransfer, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

theorem projectBid (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.bid c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.bid = CheckedDispatch.exactly Bid.count
      (Handler.entry Seed.bidHandler LeanSVM.getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := inner
  have called : RanWith st.cpiHandler
      (Handler.entry Seed.bidHandler LeanSVM.getClockSlot Err.invalidArgument) c ms sg ix pid d calls :=
    ⟨st, post, rfl, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked,
      run, after, recorded⟩
  have apart : StrictInput.Prefix 7 c ms sg ix pid := by
    exact (HandlerContract.StrictInput.Prefix.of_ok Err.invalidArgument bounds same (by decide : 7 < 2 ^ 64)
      (by unfold Handler.entry at run; exact run)).2
  have safe : (Seed.bidHandler c.slot).toUpdateN.Safe := by dsl_safe Seed.bidHandler c.slot
  have bounded : (Seed.bidHandler c.slot).toUpdateN.Bounded := by dsl_bounded Seed.bidHandler c.slot
  obtain ⟨count, a, b, saw, sat, read, computed, _, _, wrote, _, took⟩ :=
    Handler.accepted_call Seed.bidHandler safe bounded (spec := bidTransfer)
      (when_ := fun _ _ _ => true) bidTransferSized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) bounds called
  let x := Query.trailingInputs c ms sg ix pid (prefixIndex 7 count) 7
  have keys := saw.keys
  have unique : (List.ofFn x.key).Nodup := keys ▸ apart.unique
  have different : ∀ i j : Fin 7, i ≠ j → x.key i ≠ x.key j := fun i j ne eq => by
    have pairs := List.pairwise_iff_getElem.mp unique
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact pairs i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact eq)
    · exact ne (Fin.ext equal)
    · exact pairs j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact eq.symm)
  have program := (Percolator.Reward.Proofs.SubmitBid.checked (x := x) (slot := c.slot) read computed).spl
  let writes := [(x.key Bid.epoch, (bidEpochWrites b).words),
    (x.key Bid.receipt, (bidReceiptWrites a b).words)]
  have accepted : AcceptedCall st.cpiHandler splTokenProgId (SplTransfer.data a.amount)
      (SplTransfer.accounts (x.key Bid.source) (x.key Bid.escrow) (x.key Bid.bidder)) pid writes c d := by
    rw [← program]
    exact took rfl
  obtain ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩ := accepted
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, shown⟩ := SplTransfer.shown presents
    rw [shown.op]
    decide
  rw [policy.token_call presents.program op] at took₀
  have plain : AcceptedCall defaultCpiHandler splTokenProgId (SplTransfer.data a.amount)
      (SplTransfer.accounts (x.key Bid.source) (x.key Bid.escrow) (x.key Bid.bidder)) pid writes c d :=
    ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩
  obtain ⟨c₁, before, moved⟩ := SplTransfer.of_accepted_call (different Bid.source Bid.escrow (by decide))
    (different Bid.escrow Bid.bidder (by decide)) plain
  have untouched (i : Fin 7) (one : i ≠ Bid.epoch) (two : i ≠ Bid.receipt) :
      c₁.acctOrEmpty (x.key i) = c.acctOrEmpty (x.key i) := by
    refine before.others _ ?_
    change x.key i ∉ [x.key Bid.epoch, x.key Bid.receipt]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨different _ _ one, different _ _ two⟩
  apply projectRewardFrame live
  refine rewardFrame (writes := writes) (passed := [x.key Bid.source, x.key Bid.escrow]) wrote ?_ ?_
  · intro p member
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.head _)))
        rfl (size := 96) rfl (by decide)
    · exact rewardRecordFrame saw (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        rfl (size := 120) rfl (by decide)
  · intro j member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [← untouched Bid.source (by decide) (by decide)]
      exact ⟨moved.source.2.1, moved.sourceBytes.2.1.trans moved.source.2.1⟩
    · rw [← untouched Bid.escrow (by decide) (by decide)]
      exact ⟨moved.destination.2.1, moved.destinationBytes.2.1.trans moved.destination.2.1⟩

end Percolator.Futarchy.GovernanceBridge
