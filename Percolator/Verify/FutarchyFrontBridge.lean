import Percolator.Verify.FutarchyPinnedIR
import Percolator.Futarchy.Audit.DispatchArity

/-! Check the emitted guard constants against the declarations used by the
    source-level proof, independently of the optimized block matcher. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.DataLenBounds
open LeanSVM.Verify LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem sourceCounts : ∀ r ∈ routes, Audit.timedAccounts r.opcode.toUInt8 =
    some (signExt32 (Arity.count r.opcode)).toNat := by
  have ok : routes.all (fun r => decide (Audit.timedAccounts r.opcode.toUInt8 =
      some (signExt32 (Arity.count r.opcode)).toNat)) = true := by decide
  intro r mem
  exact of_decide_eq_true (List.all_eq_true.mp ok r mem)

/-- Enter the actual tagged helper in the pinned operational semantics.
    The observed count selects an error or the body after both guards.
    The count is the source declaration for this instruction byte. -/
theorem reachGuard {p : Program} {l : DataLenLayout} {x : Input}
    (front : checkFront p = true) (base : x.ptr = l.inputBase)
    (headers : l.InitHeadersIntact x.initMem) (words : l.IxHeadersIntact x.initMem)
    (ne : 0 < l.ixLen) (valid : loadBytes x.initMem l.ixBase .b1 ∈ routes.map Route.opcode) :
    ∃ r ∈ routes, r.opcode = loadBytes x.initMem l.ixBase .b1 ∧
      Audit.timedAccounts r.opcode.toUInt8 = some (signExt32 (Arity.count r.opcode)).toNat ∧
      ∃ f pat c out, findHelper? p.helpers.toList r.label = some f ∧
        Checked p l (initCursor p x headBlock) c ∧
        Checked p l (enter f (Arity.minBlock pat (Arity.count r.opcode)) (callState f c) c.env) out ∧
        IRReachWithCalls p (initCursor p x headBlock) out ∧
        Arity.Guarded l f (Arity.count r.opcode) pat (callState f c) c.env out := by
  obtain ⟨_, c, path, reached⟩ := frontSound front x base headers words
  rcases reached with ⟨empty | miss, _⟩ |
      ⟨_, _, _, _, _, r, mem, op, _, stmts, f, pat, out, lookup, params, block, inside, guarded⟩
  · exact absurd empty (Nat.ne_of_gt ne)
  · obtain ⟨r, mem, eq⟩ := List.mem_map.mp valid
    exact absurd eq (miss r mem)
  refine ⟨r, mem, op, sourceCounts r mem, f, pat, c, out, lookup, path, inside, ?_, guarded⟩
  have jump := IRReachWithCalls.enterCallTagWord (irReachWithCalls_of_irSegs path.run)
    stmts lookup (by rw [params]; rfl) (blk0 := Arity.minBlock pat (Arity.count r.opcode)) block
  exact .seg jump inside.run

end Percolator.Futarchy.Optimized
