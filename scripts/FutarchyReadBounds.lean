import Lean
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify
import Percolator.Verify.FutarchyFrontIR

/-!
Check the exact optimized program from the strict compiler. Search up to 32
account slots, then replay the original VC. Keep the checker's minimum slot
precondition separate from the search limit. No synthetic helper contracts,
IR substitutions, compiler patches or alternative entry points. The separate
walk proof covers the exact entry prefix and cannot authorize the full ELF.
-/
set_option autoImplicit false
open Lean LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds

namespace FutarchyReadBounds

def findCert (p : Program) (arity : Nat) : Option DataLenBoundsCert :=
  (inferDataLenBoundsCert p 32).filter fun c =>
    checkDataLenBounds c p && decide (c.minSlots ≤ arity)

/-- The wider search is untrusted. Only the pinned checker can give a pass. -/
theorem accepted {p : Program} {arity : Nat} {c : DataLenBoundsCert}
    (h : findCert p arity = some c) :
    checkDataLenBounds c p = true ∧ c.minSlots ≤ arity := by
  have ok := (Option.filter_eq_some_iff.mp h).2
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using ok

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

/-- Independent of the slot count, rank, register facts and helper contracts. -/
theorem unsupportedSyscall (slots rank : Nat) (helpers : List Func) (contracts : HelperCerts)
    (env : DataLenEnv) (dest : Option VReg) (sym : String) (args : Array VReg)
    (a : isPureSyscall sym = false) (b : isMemReadSyscall sym = false)
    (c : isStackOutSyscall sym = false) (d : isCpiSyscall sym = false) :
    checkAndStepStmt slots rank helpers contracts env (.syscall dest sym args) = none := by
  simp [checkAndStepStmt, checkAndStepStmtCore, a, b, c, d]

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

/-- Direct calls are reported independently of the certificate's control-flow
    facts. A syntactic site alone is not a witness of runtime reachability. -/
def directCalls (p : Program) : IO Unit := do
  let mut count := 0
  for b in p.entry.blocks do
    for s in b.stmts do
      match s with
      | .call _ label _ | .callTagWord _ _ label _ =>
        if let some f := p.helpers.toList.find? (fun g => g.labelPrefix == label) then
          unless funcHasNoCpi f do
            if count < 5 then IO.println s!"CPI call from entry bb{b.id} to {f.name}"
            count := count + 1
      | _ => pure ()
  IO.println s!"Direct calls to CPI helpers = {count}"

/-- Counts describe the optimized IR, including potentially unreachable blocks.
    They are not a claim that every site is reached or unsafe. -/
def describe (p : Program) : IO Unit := do
  let mut unknown : List (String × Nat) := []
  let mut allocations := 0
  let mut cpiHelpers := 0
  for f in p.helpers do
    if !funcHasNoCpi f then cpiHelpers := cpiHelpers + 1
  for f in p.helpers.push p.entry do
    for block in f.blocks do
      for stmt in block.stmts do
        match stmt with
        | .syscall _ name _ =>
          unless isPureSyscall name || isMemReadSyscall name ||
              isStackOutSyscall name || isCpiSyscall name do
            let seen := (assocGet unknown name).getD 0
            if seen == 0 then IO.println s!"Unmodelled syscall {name} at {f.name} bb{block.id}"
            unknown := assocSet unknown name (seen + 1)
        | .alloc .. => allocations := allocations + 1
        | _ => pure ()
  for (name, n) in unknown do IO.println s!"{name} sites = {n}"
  IO.println s!"CPI helpers = {cpiHelpers}/{p.helpers.size}, allocations = {allocations}"

/-- Untrusted diagnostic only. Report the first failed obligation without
    assuming any helper result. This uses the pinned transfer and CFG rules.
    Only findCert above can authorize the artifact. -/
private def obligation (env : DataLenEnv) : Stmt → String
  | .load _ _ base off => s!"load through {reprStr (env.getReg base)} offset {off.toInt}"
  | .store _ base off _ | .storeImm _ base off _ =>
    s!"store through {reprStr (env.getReg base)} offset {off.toInt}"
  | .syscall _ sym args => s!"syscall {sym} {reprStr (args.map env.getReg)}"
  | .call _ label _ | .callTagWord _ _ label _ => s!"call {label}"
  | _ => "statement"

private partial def traceFunc (slots : Nat) (helpers : List Func) (f : Func)
    (c : FuncDataLenCert) (known : HelperCerts) (path : String) :
    Except String (FuncDataLenCert × HelperCerts) := do
  let blocks := f.blocks.toList
  let input := DataLenEnv.ofParams f.params c.paramKinds c.paramMinLens c.paramPreCpi
  let mut facts : List (BlockId × DataLenEnv) := [(0, input)]
  let mut todo : List BlockId := [0]
  let mut contracts := known
  for _ in [:(f.blocks.size + 1) * 32] do
    let bid :: tail := todo | break
    let some b := findBlockById? blocks bid | throw s!"{path}: missing block {bid}"
    let some initial := assocGet facts bid | throw s!"{path}: missing block input {bid}"
    let mut env := initial
    let mut index := 0
    for s in b.stmts do
      let site := s!"{path}/{f.name}:bb{bid}[{index}]"
      match s with
      | .call _ label args | .callTagWord _ _ label args =>
        let some hf := helpers.find? (fun h => h.labelPrefix == label)
          | throw s!"{site} missing helper {label}"
        unless contracts.any (fun p => p.1 == label && callAccepts c.rank env hf args p.2) do
          if c.rank == 0 then throw s!"{site} depth limit"
          unless funcHasNoCpi hf do throw s!"{site} CPI helper {hf.name}"
          let hc : FuncDataLenCert :=
            { paramKinds := args.map env.getReg, paramMinLens := env.minLen,
              paramPreCpi := env.preCpi, rank := c.rank - 1, blocks := [] }
          let (found, next) ← traceFunc slots helpers hf hc contracts site
          contracts := next ++ [(label, found)]
      | _ => pure ()
      let some after := checkAndStepStmt slots c.rank helpers contracts env s
        | throw s!"{site} {obligation env s}"
      env := after
      index := index + 1
    let some (updated, queue) := propagateTerm blocks b env facts tail
      | throw s!"{path}/{f.name}:bb{bid} edge"
    facts := updated
    todo := queue
  unless todo.isEmpty do throw s!"{path}/{f.name}: worklist limit"
  let mut result : Option PtrKind := none
  for b in f.blocks do
    if let .ret v := b.term then
      if let some initial := assocGet facts b.id then
        let some after := checkAndStepStmts slots c.rank helpers contracts b.stmts.toList initial
          | throw s!"{path}/{f.name}:bb{b.id} replay"
        let k := after.getReg v
        result := some (match result with | none => k | some old => old.join k)
  return ({ c with retKind := result.getD .unknown, blocks := facts }, contracts)

private def diagnose (p : Program) (slots : Nat) : IO Unit := do
  let kinds := if p.entry.params.size == 0 then #[] else
    #[PtrKind.inputPtr] ++ Array.replicate (p.entry.params.size - 1) PtrKind.unknown
  let c : FuncDataLenCert := { paramKinds := kinds, rank := maxInferDepth, blocks := [] }
  match traceFunc slots p.helpers.toList p.entry c [] "" with
  | .error why => IO.println s!"Diagnostic slots={slots}: {why}"
  | .ok _ => IO.println s!"Diagnostic slots={slots}: check final contracts and slot preconditions"

structure Target where
  mod : Name
  entry : Name
  shortest : Nat

-- Shortest supported instructions are settle, SettleEpoch and the one-account matcher.
def target : String → Option Target
  | "futarchy" => some ⟨`Percolator.FutarchyModule, `Percolator.Futarchy.Timed.dispatch, 2⟩
  | "reward" => some ⟨`Percolator.RewardModule, `Percolator.Reward.Handlers.dispatch, 6⟩
  | "matcher" => some ⟨`Percolator.TestMatcher, `Percolator.TestMatcher.entry, 1⟩
  | _ => none

/-- Negative control for the prefix checker. Only this control sees the mutated
    helper. No inference or compilation uses it. -/
def alteredStride (p : Program) : Program :=
  { p with helpers := p.helpers.map fun f =>
    if f.labelPrefix == "fn_1_" then
      { f with blocks := f.blocks.map fun b =>
        if b.id == 2 then { b with stmts := b.stmts.setIfInBounds 0 (.load .b8 8 0 88) }
        else b }
    else f }

end FutarchyReadBounds

open FutarchyReadBounds

/-- Exit 0 only on a checked certificate for this exact ELF. Exit 2 for
    missing bounds evidence. Build or artifact failures are separate errors. -/
def main (args : List String) : IO UInt32 := do
  let [key, path] := args | do
    IO.eprintln "Usage: futarchy-read-bounds (futarchy|reward|matcher) <strict-built.so>"
    return 1
  let some t := target key | do
    IO.eprintln s!"Unknown target {key}"
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := t.mod }] {}
  match compileEntrypointCertifiedWith .strict env t.entry {} with
  | .error err =>
    IO.eprintln err
    return 1
  | .ok r =>
    unless r.lowerValid && r.optValid && r.refinementValid && r.translationValid &&
        r.lowerEvidence?.isSome do
      IO.eprintln "Incomplete strict certificate"
      return 1
    unless r.elfBytes == (← IO.FS.readBinFile path) do
      IO.eprintln s!"ELF mismatch for {t.entry}"
      return 1
    IO.println s!"Exact strict ELF {t.entry} ({r.elfBytes.size} bytes)"
    if key == "futarchy" then
      unless Percolator.Futarchy.Optimized.checkWalk r.optProg do
        IO.eprintln "Walk certificate does not match the optimized entry or helpers"
        return 1
      if Percolator.Futarchy.Optimized.checkWalk (alteredStride r.optProg) then
        IO.eprintln "Walk certificate accepted a changed length offset"
        return 1
      unless Percolator.Futarchy.Optimized.checkRoutes r.optProg do
        IO.eprintln "Opcode routing does not match the optimized dispatcher"
        return 1
      unless Percolator.Futarchy.Optimized.checkCounts r.optProg do
        IO.eprintln "Some arity checks do not match the optimized handlers"
        for route in Percolator.Futarchy.Optimized.routes do
          if let some f := ProgramRefinement.findHelper? r.optProg.helpers.toList route.label then
            unless Percolator.Futarchy.Optimized.Arity.accepts f route.opcode do
              IO.eprintln s!"Unmatched arity: {route.opcode} {f.name}"
        return 1
      IO.println "CHECKED routes: all 30 opcodes and both arity guards in each helper"
      IO.println "CHECKED prefix: count, marker, length, stride, loop, ix_len and opcode (full slots)"
      IO.println "REJECTED mutation: length offset 80 changed to 88"
    describe r.optProg
    directCalls r.optProg
    match findCert r.optProg t.shortest with
    | none =>
      diagnose r.optProg t.shortest
      diagnose r.optProg 32
      IO.eprintln s!"BLOCKED {key} — no validated read-bounds certificate (search 1..32, shortest {t.shortest})"
      return 2
    | some c =>
      IO.println s!"PASS {key} — checkDataLenBounds (minSlots={c.minSlots})"
      return 0
