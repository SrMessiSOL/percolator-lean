import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.Hygiene
import Percolator.Conditional.Audit.Program

/-! # A successful conditional Reward call ran one of the listed rows -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler

-- Keep the external word offsets pinned independently of the named record accessors.
example : Session.outcomeOff = 200 ∧ Session.vetoHeldOff = 176 ∧
    Percolator.Reward.Rec.Reward.pendingClaimsOff = 312 := ⟨rfl, rfl, rfl⟩

theorem dispatch_eq : dispatch = dispatchRows rows Err.invalidInstructionData :=
  funext fun _ => DslEvent.verifiedBody_eq ..

theorem unique : (rows.map Prod.fst).Nodup := by
  change Percolator.Conditional.Audit.Program.opcodes.Nodup
  decide

/-- Membership in the actual table fixes the handler of a call. -/
theorem routes {op : UInt8} {run : Ptr → SolanaM Unit} (member : (op, run) ∈ rows) :
    Attempt.Routes dispatch op run :=
  Attempt.Routes.of_rows dispatch_eq member unique

theorem onlyListed : Percolator.Conditional.Audit.Program.OnlyListed := by
  intro c c' ms sg ix pid bounds ran
  rw [dispatch_eq] at ran
  obtain ⟨long, _, member, _⟩ := ran.row bounds unique
  exact ⟨long, show byteArrayRead ix 0 ∈ rows.map Prod.fst from List.mem_map_of_mem (f := Prod.fst) member⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Program."

end Percolator.Conditional.Proofs.Program
