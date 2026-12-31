import Percolator.Conditional.Audit.Shared
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Percolator.Conditional.Proofs.Shared
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.Shared

private theorem sameRow {op : UInt8} {run : Ptr → SolanaM Unit}
    (here : (op, run) ∈ rows)
    (there : Attempt.Routes Percolator.Reward.Handlers.dispatch op run) :
    Attempt.Routes dispatch op Percolator.Reward.Handlers.dispatch := by
  intro c ms sg ix pid st fits mem nonempty tag
  exact (Program.routes here c ms sg ix pid st fits mem nonempty tag).trans
    (there c ms sg ix pid st fits mem nonempty tag).symm

theorem ordinary : Ordinary := by
  intro op listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact sameRow (run := Percolator.Reward.Handlers.handleInitReward) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))
  · exact sameRow (run := Percolator.Reward.Handlers.startEpochEntry) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))
  · exact sameRow (run := Percolator.Reward.Handlers.handleSubmitBid) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))
  · exact sameRow (run := Percolator.Reward.Handlers.settleEpochEntry) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))
  · exact sameRow (run := Percolator.Reward.Handlers.claimQuoteEntry) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))

theorem constructors : Constructors := by
  constructor
  · exact Program.routes (run := openRealm) (by simp [rows])
  · exact Program.routes (run := propose) (by simp [rows])

theorem guarded : Percolator.ConditionalChecksInside := Reads.conditionalChecksInside

end Percolator.Conditional.Proofs.Shared
