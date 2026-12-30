import Percolator.Verify.FutarchyClaimFrames
import Percolator.Verify.FutarchyDeployed
import LeanSVM.Verify.DslAuto

/-! The live swap calls the deployed claim dispatcher twice. For a
    zero amount it selects the read-only receipt instead of moving tokens. -/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

theorem emptyClaimFrame (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling Live.emptyClaim c ms sg ix pid d calls) : RewardFrame c d := by
  have row : Live.emptyClaim = exactly Claims.Move.count
      (Handler.entry Live.Swap.emptyHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨_, _, _, _, before, done, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote,
    after, same, slot, _⟩ := Handler.ran Live.Swap.emptyHandler
      (by dsl_safe Live.Swap.emptyHandler c.slot) (by dsl_bounded Live.Swap.emptyHandler c.slot)
      bounds inner (by decide)
  change Wrote c (commitIx c ms sg before) pid [] at wrote
  change (Pure.pure () : SolanaM Unit) before = .ok () done at after
  cases after
  exact rewardFrame (WroteBut.of_agree (passed := []) wrote (fun j _ => same j) slot)
    (by intro _ h; cases h) (by intro _ h; cases h)

private theorem claimChoice (split : Bool) (amount : UInt64) {entry : Ptr → SolanaM Unit}
    (member : (Live.Swap.claimOp split amount, entry) ∈ Timed.rows) :
    entry = Live.emptyClaim ∨ entry = Claims.split ∨ entry = Claims.merge := by
  unfold Live.Swap.claimOp at member
  split at member <;> (try split at member)
  all_goals
    simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact absurd h.1 (by decide)
    | exact .inl h.2
    | exact .inr (.inl h.2)
    | exact .inr (.inr h.2)

theorem liveClaimFrame (split : Bool) (amount : UInt64) {rest : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)}
    (nested : CalleeRan pid Timed.dispatch (Live.Swap.claimOp split amount :: rest) accounts c d) :
    RewardFrame c d := by
  obtain ⟨entry, signers, data, trace, member, bounds, ran⟩ := calleeRow nested
  rcases claimChoice split amount member with rfl | rfl | rfl
  · exact emptyClaimFrame bounds ran
  · exact claimSplitFrame bounds ran
  · exact claimMergeFrame bounds ran

end Percolator.Futarchy.GovernanceBridge
