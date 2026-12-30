import Percolator.Verify.FutarchyRouteIR
import Percolator.Verify.FutarchyArityIR

/-!
# From entry to the handler's actual arity check

Tie the checked account walk, opcode comparisons and exact helper selected
by the program together. Rejected counts end in a checked tagged error.
Matching counts stop at the continuation after the guards.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 1600000

def checkCounts (p : Program) : Bool :=
  routes.all fun r =>
    match findHelper? p.helpers.toList r.label with
    | some f => Arity.accepts f r.opcode
    | none => false

def checkFront (p : Program) : Bool := checkWalk p && checkRoutes p && checkCounts p

/-- The register and memory binding from the compiler's `IRStep.callTagWord`. -/
def callState (f : Func) (c : IRCursor) : IRState :=
  initFuncIRState f [c.st.vregs 0] c.st.mem (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes

def AtHandler (p : Program) (l : DataLenLayout) (x : Input) (c : IRCursor) : Prop :=
  ((l.ixLen = 0 ∨ ∀ r ∈ routes, r.opcode ≠ loadBytes x.initMem l.ixBase .b1) ∧
    c.Ret 12884901888 x.initMem x.hostState) ∨
  (0 < l.ixLen ∧ c.func = p.entry ∧ c.st.mem = x.initMem ∧ c.env = x.hostState ∧
    c.st.vregs 0 = x.ptr ∧ ∃ r ∈ routes, r.opcode = loadBytes x.initMem l.ixBase .b1 ∧
    c.bid = r.bid ∧ c.stmts = [.callTagWord r.tag r.word r.label #[0]] ∧
    ∃ f pat out, findHelper? p.helpers.toList r.label = some f ∧ f.params = #[0] ∧
      hasBlock f (Arity.minBlock pat (Arity.count r.opcode)) ∧
      Checked p l (enter f (Arity.minBlock pat (Arity.count r.opcode)) (callState f c) c.env) out ∧
      Arity.Guarded l f (Arity.count r.opcode) pat (callState f c) c.env out)

theorem frontSound {p : Program} {l : DataLenLayout} (ok : checkFront p = true)
    (x : Input) (base : x.ptr = l.inputBase) (headers : l.InitHeadersIntact x.initMem)
    (words : l.IxHeadersIntact x.initMem) :
    findBlock? p.entry.blocks.toList 0 = some headBlock ∧
    ∃ c, Checked p l (initCursor p x headBlock) c ∧ AtHandler p l x c := by
  obtain ⟨first, counts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨walk, routed⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨found, pc, prefixRun, parsed⟩ := walkSound walk x base headers words
  obtain ⟨c, run, result⟩ := routeSound walk routed parsed
  refine ⟨found, c, prefixRun.trans run, ?_⟩
  rcases result with ret | ⟨ne, fn, mem, host, input, r, member, op, bid, stmts, f, lookup, params⟩
  · exact .inl ret
  have tested := List.all_eq_true.mp counts r member
  rw [lookup] at tested
  have valid : l.IxHeadersIntact (callState f c).mem := by
    simpa [callState, initFuncIRState, mem] using words
  have arg : (callState f c).vregs 0 = l.inputBase := by
    unfold callState initFuncIRState
    rw [params, input, base]
    rfl
  obtain ⟨pat, out, entry, path, done⟩ := Arity.accepted (p := p) (f := f)
    (op := r.opcode) tested _ c.env valid arg
  exact .inr ⟨ne, fn, mem, host, input, r, member, op, bid, stmts, f, pat, out, lookup,
    params, entry, path, done⟩

end Percolator.Futarchy.Optimized
