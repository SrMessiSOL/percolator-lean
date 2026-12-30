import Lean
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify
import Percolator.Verify.FutarchyPinnedIR
import Percolator.Verify.FutarchyReturnIR
import Percolator.Verify.CpiBoundsLayout
import Percolator.Verify.CpiBoundsAlloc
import Percolator.Verify.CpiBounds

/-!
Check the exact optimized program from the strict compiler. Search up to 32
account slots, then replay the original VC. Keep the checker's minimum slot
precondition separate from the search limit. No synthetic helper contracts,
IR substitutions, compiler patches or alternative entry points. The separate
checks on the dispatcher and CPI continuations cannot authorize the full ELF.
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

/-- Independent of the slot count, rank, register facts and helper contracts. -/
theorem unsupportedSyscall (slots rank : Nat) (helpers : List Func) (contracts : HelperCerts)
    (env : DataLenEnv) (dest : Option VReg) (sym : String) (args : Array VReg)
    (a : isPureSyscall sym = false) (b : isMemReadSyscall sym = false)
    (c : isStackOutSyscall sym = false) (d : isCpiSyscall sym = false) :
    checkAndStepStmt slots rank helpers contracts env (.syscall dest sym args) = none := by
  simp [checkAndStepStmt, checkAndStepStmtCore, a, b, c, d]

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

/-- Change the first later branch and the minimum for the retirement
    instruction independently. The controls never reach the release VC. -/
def alteredRoute (p : Program) : Program :=
  { p with entry := { p.entry with blocks := p.entry.blocks.map fun b =>
      if b.id == 3 then { b with term := .brCmpImm .ne 10 2 5 #[] 6 #[] }
      else b } }

def alteredCount (p : Program) : Program :=
  { p with helpers := p.helpers.map fun f =>
      if f.labelPrefix == "fn_2_" then
        { f with blocks := f.blocks.map fun b =>
            if b.id == 0 then { b with term := .brCmpImm .ult 1 11 1 #[] 2 #[] }
            else b }
      else f }

/-- Negative controls are separate from the candidate and never feed the
    compiler. Change the successful return and insert an unguarded load
    on the error path after the retirement CPI. -/
def alteredReturn (p : Program) : Program :=
  { p with entry := { p.entry with blocks := p.entry.blocks.map fun b =>
      if b.id == 63 then { b with stmts := #[.constImm 76 1] } else b } }

def alteredAfterBurn (p : Program) : Program :=
  { p with helpers := p.helpers.map fun f =>
      if f.labelPrefix == "fn_2_" then
        { f with blocks := f.blocks.map fun b =>
            if b.id == 191 then { b with stmts := #[.load .b8 534 0 0] ++ b.stmts }
            else b }
      else f }

open Percolator.Verify.CpiBounds

def burnTail (p : Program) : Bool :=
  match ProgramRefinement.findHelper? p.helpers.toList "fn_2_" with
  | none => false
  | some f =>
    match findBlockById? f.blocks.toList 190 with
    | none => false
    | some b =>
      match b.stmts.toList.reverse with
      | .syscall dst _ args :: _ => checkSite p f b (b.stmts.size - 1) dst args
      | _ => false

/-- Count sites, not dynamic invocations. A syscall with more statements
    in the same block cannot use the block-end continuation proof. -/
def reportTails (p : Program) : IO Unit := do
  let mut total := 0
  let mut passed := 0
  let mut conditional := 0
  let mut testedBoundary := false
  for f in p.helpers.push p.entry do
    for b in f.blocks do
      for i in [:b.stmts.size] do
        if let some (.syscall dst sym args) := b.stmts[i]? then
          if isCpiSyscall sym then
            total := total + 1
            if checkSite p f b i dst args then
              passed := passed + 1
            else if Spans.check p f b i dst args (Spans.entry f b) then
              if Spans.check p f b i dst args Spans.zero then
                throw (IO.userError "Lost the distinction between empty and required pointer facts")
              if f.name == "Percolator.Futarchy.Claims.split" && b.id == 198 then
                let bad := { f with blocks := f.blocks.map fun k =>
                  if k.id == 200 then { k with stmts := #[.load .b8 459 60 81] ++ k.stmts }
                  else k }
                if Spans.check p bad b i dst args (Spans.entry f b) then
                  throw (IO.userError "Accepted an eight-byte read at header offset 81")
                testedBoundary := true
              conditional := conditional + 1
              IO.println s!"CONDITIONAL {f.name} bb{b.id} requires pointer origins"
            else
              IO.println s!"OPEN post-CPI {f.name} bb{b.id} statement {i}"
  if testedBoundary then
    IO.println "REJECTED post-split header overrun by one byte"
  IO.println s!"CHECKED post-CPI continuations {passed}/{total} with no inherited register or length facts"
  IO.println s!"CONDITIONAL post-CPI continuations {conditional}/{total} with entry origins, allocation room and transfer-vector obligations"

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
      if Percolator.Futarchy.Optimized.checkRoutes (alteredRoute r.optProg) ||
          Percolator.Futarchy.Optimized.checkCounts (alteredCount r.optProg) then
        IO.eprintln "A changed opcode or account count passed the front-end checks"
        return 1
      IO.println "REJECTED mutations: dispatcher branch and retirement count"
      unless Percolator.Futarchy.Optimized.checkReturns r.optProg &&
          !Percolator.Futarchy.Optimized.checkReturns (alteredReturn r.optProg) do
        IO.eprintln "Dispatcher return check or its control failed"
        return 1
      IO.println "CHECKED returns: 30 tagged results including errors, changed success code rejected"
      unless burnTail r.optProg && !burnTail (alteredAfterBurn r.optProg) do
        IO.eprintln "Retirement continuation check or its control failed"
        return 1
      IO.println "REJECTED post-burn load without a fresh pointer bound"
      reportTails r.optProg
      if Percolator.Verify.CpiBounds.checkArena r.optProg then
        IO.println "CHECKED frame layout and allocation bound, pointer uses still require provenance"
      else
        IO.println "OPEN frame layout or allocation bound"
      match Percolator.Verify.CpiBounds.inferCert r.optProg 32 with
      | some c =>
        if Percolator.Verify.CpiBounds.check c r.optProg && decide (c.minSlots ≤ t.shortest) then
          IO.println "CHECKED nested CPI program, independent of the pinned release gate"
        else
          IO.println "OPEN nested CPI program does not cover the minimum account count"
      | none => IO.println "OPEN nested CPI program has no whole-entry certificate"
      if Percolator.Futarchy.Optimized.cpiRoute r.optProg 3 then
        IO.println "CHECKED blocker: opcode 3 selects a CPI helper under the pinned checker"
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
