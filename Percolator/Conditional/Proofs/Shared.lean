import Percolator.Conditional.Audit.Shared
import Percolator.Reward.Proofs.CollectRealCore
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Percolator.Conditional.Proofs.Shared
open LeanSVM LeanSVM.Input LeanSVM.Verify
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
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact sameRow (run := Percolator.Reward.Handlers.collectEntry) (by simp [rows])
      (Attempt.Routes.of_rows Percolator.reward_rows (by simp))

open Percolator.Reward.Proofs.Collect in
theorem collection : Collection := by
  intro d
  let a := request d
  have route : dispatch ACC_MEM_LO d.start = Percolator.Reward.Handlers.dispatch ACC_MEM_LO a.start :=
    d.at_start (ordinary 5 (by decide))
  constructor
  · intro allowed grants answers
    obtain ⟨post, run, accepted⟩ := succeedsWithTheRealCore a allowed grants answers
    exact ⟨post, route.trans run, accepted⟩
  · rintro ⟨post, run, accepted⟩ positive deployed
    have routed := route.symm.trans run
    have ok : a.ok := ⟨post, routed, accepted⟩
    have result : d.committed = a.committed := by
      unfold Attempt.committed
      rw [d.result_of_run run accepted, a.result_of_run routed accepted] <;> rfl
    rw [result]
    obtain ⟨zero, spent⟩ := claimEmptiesTheMarket a ok positive deployed
    exact ⟨zero, spent, claimArrives a ok positive deployed⟩

theorem constructors : Constructors := by
  constructor
  · exact Program.routes (run := openRealm) (by simp [rows])
  · exact Program.routes (run := propose) (by simp [rows])

theorem guarded : Percolator.ConditionalChecksInside := Reads.conditionalChecksInside

end Percolator.Conditional.Proofs.Shared
