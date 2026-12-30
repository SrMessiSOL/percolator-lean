import LeanSVM.Compiler.DataLenBoundsSound

/-! A necessary condition on the stock checker. Reaching an unsupported
    statement rules out an accepted certificate for that input, regardless
    of inference fuel. The theorem is conditional on reachability. -/
set_option autoImplicit false

namespace Percolator.Conditional.ReadGate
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

/-- Every reachable statement must admit a transfer in the native checker.
    This includes the first statement of a called helper. -/
theorem necessary {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} {b : Block} {c : IRCursor} {s : Stmt} {rest : List Stmt}
    (valid : checkDataLenBounds cert p = true)
    (input : ValidDataLenEntryState cert l p x)
    (host : CpiHostBounded l x.hostState)
    (first : findBlock? p.entry.blocks.toList 0 = some b)
    (run : IRReachWithCalls p (initCursor p x b) c)
    (atStmt : c.stmts = s :: rest) :
    ∃ rank e, checkAndStepStmt cert.minSlots rank p.helpers.toList cert.helpers e s ≠ none := by
  have abi := valid
  simp only [checkDataLenBounds, Bool.and_eq_true] at abi
  have start : CursorInv cert l p x.hostState false cert.entry (initCursor p x b) :=
    entry_cursorInv_of_env valid input.toValidDataLenMemState
      (entry_init_env_holds abi.1.1 input) (fun h => by cases h) first
  obtain ⟨fc, reaches⟩ := reachWithCalls_preserves_cursorInv valid input.hMinSlots run
    (Or.inr host) start
  have inv : ∃ n, CursorInv cert l p x.hostState n fc c := by
    rcases reaches with a | ⟨_, a⟩
    · exact ⟨true, a⟩
    · exact ⟨false, a⟩
  obtain ⟨_, _, _, _, _, env, _, _, _, steps, _⟩ := inv
  refine ⟨fc.rank, env, fun impossible => ?_⟩
  simp [atStmt, checkAndStepStmts, impossible] at steps

theorem taggedCpi {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} {b : Block} {c : IRCursor} {rest : List Stmt} {f : Func}
    {label : String} {t w : VReg} {args : Array VReg}
    (input : ValidDataLenEntryState cert l p x)
    (host : CpiHostBounded l x.hostState)
    (first : findBlock? p.entry.blocks.toList 0 = some b)
    (run : IRReachWithCalls p (initCursor p x b) c)
    (atStmt : c.stmts = .callTagWord t w label args :: rest)
    (lookup : p.helpers.toList.find? (fun g => g.labelPrefix == label) = some f)
    (invokes : funcHasNoCpi f = false) :
    checkDataLenBounds cert p ≠ true := by
  intro valid
  obtain ⟨rank, env, must⟩ := necessary valid input host first run atStmt
  have absent := noCpiLookup rank env args valid lookup invokes
  simp [checkAndStepStmt, checkAndStepStmtCore, lookup, absent] at must

theorem directCpi {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} {b : Block} {c : IRCursor} {rest : List Stmt} {f : Func}
    {label : String} {dest : Option VReg} {args : Array VReg}
    (input : ValidDataLenEntryState cert l p x)
    (host : CpiHostBounded l x.hostState)
    (first : findBlock? p.entry.blocks.toList 0 = some b)
    (run : IRReachWithCalls p (initCursor p x b) c)
    (atStmt : c.stmts = .call dest label args :: rest)
    (lookup : p.helpers.toList.find? (fun g => g.labelPrefix == label) = some f)
    (invokes : funcHasNoCpi f = false) :
    checkDataLenBounds cert p ≠ true := by
  intro valid
  obtain ⟨rank, env, must⟩ := necessary valid input host first run atStmt
  have absent := noCpiLookup rank env args valid lookup invokes
  simp [checkAndStepStmt, checkAndStepStmtCore, lookup, absent] at must

theorem unmodelled {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} {b : Block} {c : IRCursor} {rest : List Stmt}
    {dest : Option VReg} {sym : String} {args : Array VReg}
    (input : ValidDataLenEntryState cert l p x)
    (host : CpiHostBounded l x.hostState)
    (first : findBlock? p.entry.blocks.toList 0 = some b)
    (run : IRReachWithCalls p (initCursor p x b) c)
    (atStmt : c.stmts = .syscall dest sym args :: rest)
    (a : isPureSyscall sym = false) (b' : isMemReadSyscall sym = false)
    (d : isStackOutSyscall sym = false) (e : isCpiSyscall sym = false) :
    checkDataLenBounds cert p ≠ true := by
  intro valid
  obtain ⟨_, _, must⟩ := necessary valid input host first run atStmt
  simp [checkAndStepStmt, checkAndStepStmtCore, a, b', d, e] at must

/-- Both PDA syscalls used by the account gates lie outside the four
    syscall classes understood by the pinned transfer function. -/
theorem pda {p : Program} {l : DataLenLayout} {cert : DataLenBoundsCert}
    {x : Input} {b : Block} {c : IRCursor} {rest : List Stmt}
    {dest : Option VReg} {sym : String} {args : Array VReg}
    (input : ValidDataLenEntryState cert l p x)
    (host : CpiHostBounded l x.hostState)
    (first : findBlock? p.entry.blocks.toList 0 = some b)
    (run : IRReachWithCalls p (initCursor p x b) c)
    (atStmt : c.stmts = .syscall dest sym args :: rest)
    (op : sym = "sol_create_program_address" ∨ sym = "sol_try_find_program_address") :
    checkDataLenBounds cert p ≠ true := by
  rcases op with rfl | rfl <;>
    exact unmodelled input host first run atStmt (by decide) (by decide) (by decide) (by decide)

#print axioms directCpi
#print axioms pda
#print axioms taggedCpi
#print axioms unmodelled
end Percolator.Conditional.ReadGate
