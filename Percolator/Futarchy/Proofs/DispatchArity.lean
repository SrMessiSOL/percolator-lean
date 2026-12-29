import Percolator.Futarchy.Audit.DispatchArity
import LeanSVM.Verify.PromiseHandler

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch Percolator.Futarchy.Audit

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Recover the exact guard installed by the unroller for each real row.
    Account creation at opcode 17 puts the guard outside the unroller. -/
private theorem guardedRow (row : UInt8 × (Ptr → SolanaM Unit)) (mem : row ∈ Timed.rows) :
    ∃ n inner, row.2 = exactly n inner Err.invalidArgument ∧ timedAccounts row.1 = some n ∧ n < 2 ^ 64 := by
  simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | refine ⟨_, _, funext fun _ => DslEvent.verifiedBody_eq .., rfl, ?_⟩
    | refine ⟨_, _, rfl, rfl, ?_⟩
  all_goals decide

theorem timedDispatchArity : TimedDispatchArity := by
  intro dep c c' ms sg ix calls program step
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have router : Timed.dispatch = dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [program, router] at ran
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  obtain ⟨n, inner, eq, declared, small⟩ := guardedRow (byteArrayRead ix 0, handler) member
  change handler = exactly n inner Err.invalidArgument at eq
  change timedAccounts (byteArrayRead ix 0) = some n at declared
  have count := (RanCalling.exactly bounds (eq ▸ done) small).1
  exact ⟨long, count.symm ▸ declared, handler, member, done⟩

end Percolator.Futarchy.Proofs
