import LeanSVM.Compiler.DataLenBoundsSound
import Percolator.Verify.FutarchyFrontIR

/-!
# Why searching more slots cannot certify this program

This is a limitation of the pinned certificate language. It says nothing
about a memory violation in any handler. The witness uses an actual IR
path to a tagged call, without presupposing that the callee succeeds.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 1400000

/-- A CPI in a helper disqualifies its contract at every search depth.
    This says nothing about whether a particular call site is reachable. -/
theorem helperContract {p : Program} {c : DataLenBoundsCert} {f : Func}
    {label : String} {hc : FuncDataLenCert}
    (h : checkDataLenBounds c p = true)
    (member : (label, hc) ∈ c.helpers)
    (lookup : p.helpers.toList.find? (fun g => g.labelPrefix == label) = some f) :
    funcHasNoCpi f = true := by
  simp only [checkDataLenBounds, Bool.and_eq_true, List.all_eq_true] at h
  have checked := h.2 (label, hc) member
  simp only [lookup, Bool.and_eq_true] at checked
  exact checked.1

/-- The checker cannot select any helper contract for a call to a procedure
    containing CPI. This is independent of the arity and inference depth. -/
theorem noCpiLookup {p : Program} {c : DataLenBoundsCert} {f : Func}
    {label : String} (rank : Nat) (env : DataLenEnv) (args : Array VReg)
    (valid : checkDataLenBounds c p = true)
    (lookup : p.helpers.toList.find? (fun g => g.labelPrefix == label) = some f)
    (invokes : funcHasNoCpi f = false) :
    c.helpers.find? (fun pair => pair.1 == label && callAccepts rank env f args pair.2) = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨name, hc⟩ mem
  by_cases eq : name = label
  · subst name
    have impossible := helperContract valid mem lookup
    simp [invokes] at impossible
  · simp [eq]

/-- A direct CPI-free entry and a byte selecting a CPI-containing helper.
    Require existence and check all matches, independently of uniqueness. -/
def cpiRoute (p : Program) (op : UInt64) : Bool :=
  funcHasNoCpi p.entry && routes.any (fun r => r.opcode == op) &&
    routes.all fun r =>
      if r.opcode = op then
        match findHelper? p.helpers.toList r.label with
        | some f => !funcHasNoCpi f
        | none => false
      else true

/-- No valid certificate of the pinned form can cover even one such
    serialized call. There is no assumption about the CPI host, because
    the verified segment ends at the call in the CPI-free entry. -/
theorem pinnedRejects {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} (front : checkFront p = true)
    (input : ValidDataLenEntryState cert l p x)
    (base : x.ptr = l.inputBase) (headers : l.InitHeadersIntact x.initMem)
    (words : l.IxHeadersIntact x.initMem) (ne : 0 < l.ixLen)
    (row : cpiRoute p (loadBytes x.initMem l.ixBase .b1) = true) :
    checkDataLenBounds cert p ≠ true := by
  intro valid
  simp only [cpiRoute, Bool.and_eq_true] at row
  obtain ⟨⟨entry, someRow⟩, allRows⟩ := row
  obtain ⟨found, c, path, reached⟩ := frontSound front x base headers words
  rcases reached with ⟨empty | miss, _⟩ |
      ⟨_, _, _, _, _, r, mem, op, _, stmts, f, _, _, lookup, _⟩
  · exact Nat.ne_of_gt ne empty
  · obtain ⟨r, mem, eq⟩ := List.any_eq_true.mp someRow
    exact miss r mem (eq_of_beq eq)
  have invokes : funcHasNoCpi f = false := by
    have selected := List.all_eq_true.mp allRows r mem
    simpa [op, lookup] using selected
  have abi := valid
  simp only [checkDataLenBounds, Bool.and_eq_true] at abi
  have init := entry_cursorInv_of_env (noCpi := true) valid input.toValidDataLenMemState
    (entry_init_env_holds abi.1.1 input) (fun _ => entry) found
  have inv := (segs_preserves_cursorInv_and_headers valid input.hMinSlots path.run
    (Or.inl rfl) init).1
  obtain ⟨_, _, _, _, env, _, _, _, steps, _⟩ := inv
  have fn : p.helpers.toList.find? (fun g => g.labelPrefix == r.label) = some f := lookup
  have absent := noCpiLookup cert.entry.rank env #[0] valid fn invokes
  rw [stmts] at steps
  simp only [checkAndStepStmts, checkAndStepStmt, checkAndStepStmtCore, fn] at steps
  simp [absent] at steps

end Percolator.Futarchy.Optimized
