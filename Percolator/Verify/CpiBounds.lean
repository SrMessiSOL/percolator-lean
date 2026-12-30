/-
  SPDX-License-Identifier: Apache-2.0
  Adapted from aeyakovenko/lean-svm, LeanSVM/Compiler/DataLenBounds
  (VC, Infer and Sound), revision 8393f43f591e5caf7a0b4e68725d0d231bc7bc44.
  This fork adds a separate check and proof for effectful helper calls.
  The pinned compiler, input representation and IR semantics are unchanged.
-/
import LeanSVM.Compiler.DataLenBoundsInfer
import LeanSVM.Compiler.LowerProofs

/-!
# Bounds across nested CPI

Use the original contracts, lookup order and strict rank decrease.
A helper can change live account lengths directly or through its callees.
Forget all dependent facts on return, including any previous walk, and
treat the result registers as unknown. No declaration of purity is trusted.
Only the checker is trusted by the soundness proof. Inference is a search.
-/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds

def result (env : DataLenEnv) (dst : Option VReg) : DataLenEnv :=
  match dst with
  | some d => env.setReg d .unknown
  | none => env

def afterStep (env : DataLenEnv) (s : Stmt) (post : DataLenEnv) : DataLenEnv :=
  match s with
  | .call dst _ _ => result env.scrubDataLen dst
  | .callTagWord t w _ _ => (env.scrubDataLen.setReg t .unknown).setReg w .unknown
  | _ => post

def transfer (numSlots rank : Nat) (helpers : List Func) (contracts : HelperCerts)
    (env : DataLenEnv) (s : Stmt) : Option DataLenEnv :=
  (checkAndStepStmt numSlots rank helpers contracts env s).map (afterStep env s)

def transferList (numSlots curRank : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert)) :
    List Stmt → DataLenEnv → Option DataLenEnv
  | [], env => some env
  | s :: rest, env =>
    match transfer numSlots curRank helpers helperCerts env s with
    | some env' => transferList numSlots curRank helpers helperCerts rest env'
    | none => none

/-- Common edge checks for both a full block and the continuation after a call. -/
def verifyTerm (blocks : List Block) (fcert : FuncDataLenCert)
    (env1 : DataLenEnv) (term : Term) : Bool :=
  match term with
  | .jmp tgt args =>
    checkEdge blocks fcert.blocks env1 tgt args
  | .br _ tBlk tArgs eBlk eArgs
  | .brCmp _ _ _ tBlk tArgs eBlk eArgs
  | .brCmpImm _ _ _ tBlk tArgs eBlk eArgs =>
    let (tEnv, eEnv) := refineTerm term env1
    let (tOk, eOk) := termFeasible term env1
    (!tOk || checkEdge blocks fcert.blocks tEnv tBlk tArgs) &&
    (!eOk || checkEdge blocks fcert.blocks eEnv eBlk eArgs)
  | .ret v =>
    PtrKind.le (env1.getReg v) fcert.retKind
  | .unreach => true
  | .retTagWord _ _ => true

def verifyBlock (numSlots : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (blocks : List Block) (fcert : FuncDataLenCert) (blk : Block) : Bool :=
  match assocGet fcert.blocks blk.id with
  | none => true
  | some env0 =>
    env0.slotsInRange numSlots &&
    match transferList numSlots fcert.rank helpers helperCerts blk.stmts.toList env0 with
    | none => false
    | some env1 =>
      verifyTerm blocks fcert env1 blk.term

/-- Check that every block in `f` satisfies its certificate entry, and block 0 subsumes the
    function's parameter contract. -/
def verifyFunc (numSlots : Nat) (helpers : List Func)
    (helperCerts : List (String × FuncDataLenCert))
    (f : Func) (fcert : FuncDataLenCert) : Bool :=
  let blocks := f.blocks.toList
  fcert.paramKinds.size == f.params.size &&
  listNoDupNat f.params.toList &&
  (match findBlockById? blocks 0, assocGet fcert.blocks 0 with
   | some _, some env0 =>
     let initEnv := DataLenEnv.ofParams f.params fcert.paramKinds fcert.paramMinLens fcert.paramPreCpi
     initEnv.slotsInRange numSlots && initEnv.le env0
   | _, _ => false) &&
  blocks.all (verifyBlock numSlots helpers helperCerts blocks fcert)

/-- Fail on missing helpers. Each contract must verify the actual helper
    selected by the IR. This includes callee loads, stores and CPI sites. -/
def checkHelpers (cert : DataLenBoundsCert) (prog : Program) : Bool :=
  let helpers := prog.helpers.toList
  cert.helpers.all fun p =>
    match helpers.find? (fun h => h.labelPrefix == p.1) with
    | none => false
    | some hf => verifyFunc cert.minSlots helpers cert.helpers hf p.2

def check (cert : DataLenBoundsCert) (prog : Program) : Bool :=
  checkEntryAbi prog.entry cert.entry &&
  verifyFunc cert.minSlots prog.helpers.toList cert.helpers prog.entry cert.entry &&
  checkHelpers cert prog

def flow (p : Program) (cert : DataLenBoundsCert) (f : Func) (fc : FuncDataLenCert) : Bool :=
  let blocks := f.blocks.toList
  blocks.all (verifyBlock cert.minSlots p.helpers.toList cert.helpers blocks fc)

/-- Step through a block, resolving each call before it is checked. -/
private def inferStmts (numSlots rank : Nat) (helpers : List Func) (resolve : CallResolver) :
    List Stmt → DataLenEnv → HelperCerts → Option (DataLenEnv × HelperCerts)
  | [], env, acc => some (env, acc)
  | s :: rest, env, acc =>
    let acc' := resolve acc s env
    match transfer numSlots rank helpers acc' env s with
    | some env' => inferStmts numSlots rank helpers resolve rest env' acc'
    | none => none

/-- `synthFuncWorklist` with calls resolved on the way. -/
private def inferWorklist (numSlots rank : Nat) (helpers : List Func) (resolve : CallResolver)
    (blocks : List Block) :
    Nat → List (BlockId × DataLenEnv) → List BlockId → HelperCerts →
      Option (List (BlockId × DataLenEnv) × HelperCerts)
  | 0, _, _, _ => none
  | _ + 1, envMap, [], acc => some (envMap, acc)
  | fuel + 1, envMap, bid :: rest, acc =>
    match findBlockById? blocks bid, assocGet envMap bid with
    | some blk, some env0 =>
      match inferStmts numSlots rank helpers resolve blk.stmts.toList env0 acc with
      | none => none
      | some (env1, acc') =>
        match propagateTerm blocks blk env1 envMap rest with
        | none => none
        | some (envMap', wl') =>
          inferWorklist numSlots rank helpers resolve blocks fuel envMap' wl' acc'
    | _, _ => none

/-- Join of the kinds returned by the reachable `ret` terminators of `f`. -/
private def inferRetKind (numSlots rank : Nat) (helpers : List Func) (acc : HelperCerts)
    (f : Func) (envMap : List (BlockId × DataLenEnv)) : PtrKind :=
  let kinds := f.blocks.toList.filterMap fun blk =>
    match blk.term, assocGet envMap blk.id with
    | .ret v, some env0 =>
      (transferList numSlots rank helpers acc blk.stmts.toList env0).map (·.getReg v)
    | _, _ => none
  match kinds with
  | [] => .unknown
  | k :: ks => ks.foldl PtrKind.join k

/-- Infer a certificate for `f` under the contract in `c` (its `blocks` and `retKind` are
    ignored), returning it with the callee contracts found. -/
private def inferFunc (numSlots : Nat) (helpers : List Func) (resolve : CallResolver)
    (f : Func) (c : FuncDataLenCert) (acc : HelperCerts) :
    Option (FuncDataLenCert × HelperCerts) :=
  let initEnv := DataLenEnv.ofParams f.params c.paramKinds c.paramMinLens c.paramPreCpi
  let fuel := (f.blocks.size + 1) * 32
  match inferWorklist numSlots c.rank helpers resolve f.blocks.toList fuel [(0, initEnv)] [0] acc with
  | none => none
  | some (envMap, acc') =>
    some ({ c with
              retKind := inferRetKind numSlots c.rank helpers acc' f envMap
              blocks := envMap }, acc')

/-- Resolve calls made by a function of rank `depth`.  Its callees get rank `depth - 1`. -/
private def inferCall (numSlots : Nat) (helpers : List Func) : Nat → CallResolver
  | 0, acc, _, _ => acc
  | depth + 1, acc, .call _ lbl args, env
  | depth + 1, acc, .callTagWord _ _ lbl args, env =>
    match helpers.find? (fun h => h.labelPrefix == lbl) with
    | none => acc
    | some hf =>
      if acc.any (fun p => p.1 == lbl && callAccepts (depth + 1) env hf args p.2) then acc
      else
        let c : FuncDataLenCert :=
          { paramKinds := args.map env.getReg
            paramMinLens := env.minLen
            paramPreCpi := env.preCpi
            rank := depth
            blocks := [] }
        match inferFunc numSlots helpers (inferCall numSlots helpers depth) hf c acc with
        | some (hc, acc') => acc' ++ [(lbl, hc)]
        | none => acc
  | _ + 1, acc, _, _ => acc

/-- Infer an entry certificate and helper contracts for `prog` with at most `maxSlots` account
    slots, keeping the smallest account count `check` accepts. -/
private def inferAtMaxSlots (prog : Program) (maxSlots : Nat) : Option DataLenBoundsCert :=
  let helpers := prog.helpers.toList
  let entry : FuncDataLenCert :=
    { paramKinds :=
        if prog.entry.params.size == 0 then #[]
        else #[.inputPtr] ++ Array.replicate (prog.entry.params.size - 1) .unknown
      rank := maxInferDepth
      blocks := [] }
  match inferFunc maxSlots helpers (inferCall maxSlots helpers maxInferDepth) prog.entry entry [] with
  | none => none
  | some (ecert, hcerts) =>
    let used := hcerts.foldl (fun a p => max a (neededSlotsOfBlocks p.2.blocks))
      (neededSlotsOfBlocks ecert.blocks)
    let cands := (List.range (maxSlots + 1)).filter (fun n => used ≤ n)
    -- Without helper contracts no call is accepted, so the entry needs no stack rank.
    let entry' := { ecert with rank := if hcerts.isEmpty then 0 else ecert.rank }
    let certAt (n : Nat) : DataLenBoundsCert := { minSlots := n, entry := entry', helpers := hcerts }
    (cands.find? (fun n => check (certAt n) prog)).map certAt

/-- Synthesize a certificate whose helper contracts are inferred from call sites.  Slot limits are
    tried in increasing order, so that the walk past the last account a program names is not
    typed as a further account. -/
def inferCert (prog : Program) (maxSlots : Nat := 16) : Option DataLenBoundsCert :=
  (List.range maxSlots).findSome? (fun i => inferAtMaxSlots prog (i + 1))

/-! ### Checking the continuation after a length-changing CPI

Start just before the block terminator. There is no knowledge of argument
registers or previous data lengths, and no assumed minimum account count.
Check both outgoing edges and all their reachable successors. A back edge
to the current block requires checking its full body as well.
-/

def cold : DataLenEnv := { preCpi := false }

def localCert (fc : FuncDataLenCert) : DataLenBoundsCert :=
  { entry := fc, minSlots := 0 }

def checkTail (p : Program) (f : Func) (b : Block) (fc : FuncDataLenCert) : Bool :=
  fc.rank == 0 && verifyTerm f.blocks.toList fc cold b.term &&
    flow p (localCert fc) f fc

def inferTail (p : Program) (f : Func) (b : Block) : Option FuncDataLenCert := do
  let blocks := f.blocks.toList
  let (start, todo) ← propagateTerm blocks b cold [] []
  let (facts, _) ← inferWorklist 0 0 p.helpers.toList (fun acc _ _ => acc) blocks
    ((blocks.length + 1) * 32) start todo []
  let fc : FuncDataLenCert := { paramKinds := #[], paramPreCpi := false, blocks := facts }
  guard (checkTail p f b fc)
  return fc

/-- Replay exactly the terminal syscall at index i in the selected block.
    The suffix must be a singleton, so there is no unchecked statement
    between the syscall and the certified terminator. -/
def checkSite (p : Program) (f : Func) (b : Block) (i : Nat)
    (dst : Option VReg) (args : Array VReg) : Bool :=
  decide (findBlockById? f.blocks.toList b.id = some b) &&
  decide (b.stmts.toList.drop i = [.syscall dst "sol_invoke_signed_c" args]) &&
  match inferTail p f b with
  | some fc => checkTail p f b fc
  | none => false

end Percolator.Verify.CpiBounds
