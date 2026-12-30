import Percolator.Verify.CpiBoundsAlloc
import Percolator.Verify.CpiBoundsSound

/-!
# Read bounds for continuations which still use account headers

Track spans which remain outside account data for every live length.
There are no assumptions about minimum live data sizes. Scratch pointers
are obtained from real alloc instructions. A pointer read from a transfer
argument vector needs a separate origin proof. No other load can introduce
a pointer. Both successors and all called bodies are checked.
-/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds.Spans
open LeanSVM.Compiler.DataLenBounds
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

abbrev Env := VReg → Nat
def zero : Env := fun _ => 0
def put (e : Env) (r : VReg) (n : Nat) : Env := fun k => if k == r then n else e k
def kill (e : Env) (d : Option VReg) : Env :=
  match d with
  | none => e
  | some r => put e r 0

def bind (e : Env) : List (VReg × Nat) → Env
  | [] => e
  | (r,n) :: xs => bind (put e r n) xs

def pass (e src : Env) (params args : Array VReg) : Env :=
  bind e (params.toList.zip (args.toList.map src))

def Span (l : DataLenLayout) (a : UInt64) (n : Nat) : Prop :=
  ∀ (m : UInt64 → UInt8) (d : UInt64) (w : Nat), 0 < w → d.toNat + w ≤ n →
    AccountDataAccessInBounds (l.liveRegions m) (a + d) w

def Holds (l : DataLenLayout) (e : Env) (st : IRState) : Prop :=
  ∀ r, Span l (st.vregs r) (e r)

variable {l : DataLenLayout} {e : Env} {st : IRState} {v : UInt64} {n : Nat}

theorem empty (l : DataLenLayout) (v : UInt64) : Span l v 0 := by
  intro _ _ _ _ h
  omega

theorem shift (base : Span l v n) (d : UInt64) :
    Span l (v + d) (n - d.toNat) := by
  intro m off w pos fits
  rw [UInt64.add_assoc]
  apply base m _ w pos
  rw [UInt64.toNat_add]
  have := Nat.mod_le (d.toNat + off.toNat) (2 ^ 64)
  omega

theorem updated {r : VReg} (h : Holds l e st) (ok : Span l v n) :
    Holds l (put e r n) (st.setVReg r v) := by
  intro k
  by_cases a : k = r
  · subst k
    simpa [put, IRState.setVReg] using ok
  · simpa [put, IRState.setVReg, a] using h k

theorem changed (h : Holds l e st) (m : UInt64 → UInt8) : Holds l e (st.setMem m) :=
  fun r => h r

theorem returned {dst : Option VReg} {m : UInt64 → UInt8} {rv : UInt64}
    (h : Holds l e st) : Holds l (kill e dst) (hostResult st dst rv m) := by
  cases dst
  · exact changed h _
  · exact updated (changed h _) (empty _ _)

theorem passed {src : Env} {orig : IRState} (h : Holds l e st) (fromSrc : Holds l src orig)
    (params args : List VReg) :
    Holds l (bind e (params.zip (args.map src)))
      (bindParallelVals st (params.zip (args.map orig.vregs))) := by
  induction params generalizing args e st with
  | nil => exact h
  | cons r rs ih =>
    cases args with
    | nil => exact h
    | cons a as' => exact ih (updated (r := r) h (fromSrc a)) as'

/-- A counter below 2^32 leaves room for any nonnegative Int32 size
    without wrapping the subtraction from the 64-bit stack cell. -/
def Counter (st : IRState) : Prop := (loadBytes st.mem stackCell .b8).toNat ≤ 2^32

theorem fresh {size : Int32} (bound : Counter st) (ok : 0 ≤ size.toInt) :
    Span l (stackCell - evalBinImm .add64 (loadBytes st.mem stackCell .b8) size)
      size.toInt.toNat := by
  intro _ off w _ fits
  apply access_in_bounds_below_acc
  unfold Counter at bound
  have cell : stackCell.toNat = 8590196728 := by decide
  have acc : ACC_MEM_LO.toNat = 17179869184 := by decide
  have lim := Int32.toInt_lt size
  have add := signExt32_add_toNat (a := loadBytes st.mem stackCell .b8) (imm := size)
    (by omega) (by omega)
  change ((stackCell - (loadBytes st.mem stackCell .b8 + signExt32 size)) + off).toNat + w ≤ _
  rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  apply Nat.le_trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.le_refl _))
  omega

/-- Only the four 64-bit entries of the transfer vector may introduce
    pointers. The origins premise is stated separately below. -/
def vector (f : Func) (sz : MemSize) (r : VReg) (off : Int16) : Bool :=
  f.labelPrefix == "fn_14_" && sz == .b8 && r == 1 && [0,8,16,24].contains off

def within (e : Env) (sz : MemSize) (r : VReg) (off : Int16) : Bool :=
  decide ((signExt16 off).toNat + rodataStride sz ≤ e r)

def allowed (e : Env) : Stmt → Bool
  | .load sz _ r off | .store sz r off _ | .storeImm sz r off _ => within e sz r off
  | .alloc _ size => decide (0 ≤ size.toInt)
  | .syscall _ sym _ => !(isMemReadSyscall sym) && !(isStackOutSyscall sym) &&
      (isPureSyscall sym || isCpiSyscall sym)
  | .constImm .. | .cmp .. | .binOp .. | .binImm .. | .call .. | .callTagWord .. => true
  | _ => false

def update (f : Func) (e : Env) : Stmt → Env
  | .load sz dst r off => put e dst (if vector f sz r off then 88 else 0)
  | .alloc dst size => put e dst size.toInt.toNat
  | .binImm op dst a imm =>
    put e dst (if op == .add64 then e a - (signExt32 imm).toNat else 0)
  | .binOp _ dst .. | .cmp _ dst .. | .constImm dst _ => put e dst 0
  | .syscall dst .. | .call dst .. => kill e dst
  | .callTagWord t w .. => put (put e t 0) w 0
  | _ => e

abbrev Visit := Func → BlockId → List Stmt → Env → Bool

def callOK (p : Program) (go : Visit) (e : Env) (label : String) (args : Array VReg) : Bool :=
  match findHelper? p.helpers.toList label with
  | none => false
  | some f =>
    match findBlock? f.blocks.toList 0 with
    | none => false
    | some b => go f 0 b.stmts.toList (pass zero e f.params args)

def bodyOK (p : Program) (go : Visit) (e : Env) : Stmt → Bool
  | .call _ label args | .callTagWord _ _ label args => callOK p go e label args
  | _ => true

def dest (f : Func) (go : Visit) (e : Env) (bid : BlockId) (args : Array VReg) : Bool :=
  match findBlock? f.blocks.toList bid with
  | none => false
  | some b => go f bid b.stmts.toList (pass e e b.params args)

def endOK (f : Func) (go : Visit) (e : Env) : Term → Bool
  | .jmp a xs => dest f go e a xs
  | .br _ a xs b ys | .brCmp _ _ _ a xs b ys | .brCmpImm _ _ _ a xs b ys =>
    dest f go e a xs && dest f go e b ys
  | _ => true

def visit (p : Program) : Nat → Visit
  | 0 => fun _ _ _ _ => false
  | fuel+1 => fun f bid ss e =>
    match ss with
    | [] =>
      match findBlock? f.blocks.toList bid with
      | none => false
      | some b => endOK f (visit p fuel) e b.term
    | s :: rest => allowed e s && bodyOK p (visit p fuel) e s &&
        visit p fuel f bid rest (update f e s)

def Ready (p : Program) (l : DataLenLayout) (c : IRCursor) : Prop :=
  ∃ fuel e, visit p fuel c.func c.bid c.stmts e = true ∧ Holds l e c.st

/-- External obligations are limited to counter room at allocations
    and the origin of the four addresses reloaded from the vector.
    The accesses to the vector itself must independently pass within. -/
structure Origins (p : Program) (l : DataLenLayout) (a : IRCursor) : Prop where
  room : ∀ c, IRReachWithCalls p a c → ∀ r size rest,
    c.stmts = .alloc r size :: rest → Counter c.st
  table : ∀ c, IRReachWithCalls p a c → ∀ sz d r off rest,
    c.stmts = .load sz d r off :: rest → vector c.func sz r off = true →
    Span l (loadBytes c.st.mem (c.st.vregs r + signExt16 off) sz) 88

end Percolator.Verify.CpiBounds.Spans
