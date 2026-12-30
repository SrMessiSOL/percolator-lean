import Percolator.Verify.FutarchyFrontIR
import Percolator.Futarchy.Audit.DispatchArity

/-! Check the emitted guard constants against the declarations used by the
    source-level proof, independently of the optimized block matcher. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem sourceCounts : ∀ r ∈ routes, Audit.timedAccounts r.opcode.toUInt8 =
    some (signExt32 (Arity.count r.opcode)).toNat := by
  have ok : routes.all (fun r => decide (Audit.timedAccounts r.opcode.toUInt8 =
      some (signExt32 (Arity.count r.opcode)).toNat)) = true := by decide
  intro r mem
  exact of_decide_eq_true (List.all_eq_true.mp ok r mem)

end Percolator.Futarchy.Optimized
