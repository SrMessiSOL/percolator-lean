import Percolator.Verify.FutarchyCheckedIR
import Percolator.Verify.FutarchyCursor

/-!
# The optimized account walk

The compiler's general data-length analysis loses the relation between
the remaining count and the current account when entering a helper.
This certificate instead matches the actual optimized blocks and proves
the memory checks and return values together by induction on that count.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 1500000
variable {p : Program} {l : DataLenLayout}

-- The certificate is deliberately specific to this compiler output. Structural
-- equality includes registers, arguments, offsets, branch directions and targets.
def headBlock : Block :=
  ⟨0, #[], #[.load .b8 1 0 0, .binImm .add64 3 0 8, .call (some 4) "fn_0_" #[3,1],
    .load .b8 5 4 0, .constImm 8 12884901888], .brCmpImm .ult 5 1 212 #[8] 2 #[]⟩

def rejectEmpty : Block := ⟨212, #[248], #[], .ret 248⟩

def opcodeBlock : Block :=
  ⟨2, #[], #[.load .b1 10 4 8], .brCmpImm .ne 10 0 3 #[] 4 #[]⟩

def marker : Block :=
  ⟨0, #[], #[.load .b1 1 0 0], .brCmpImm .ne 1 255 1 #[] 2 #[]⟩

def stride : Block :=
  ⟨2, #[], #[.load .b8 8 0 80, .binImm .add64 10 8 10343,
    .binImm .and64 12 10 (-8), .binOp .add64 13 0 12], .ret 13⟩

def start : Block := ⟨0, #[], #[], .jmp 1 #[0,1]⟩
def testCount : Block := ⟨1, #[2,3], #[], .brCmpImm .ne 3 0 2 #[] 15 #[2]⟩
def iterate : Block := ⟨2, #[], #[.call (some 6) "fn_1_" #[2], .binImm .add64 8 3 (-1)],
    .jmp 1 #[6,8]⟩
def finish : Block := ⟨15, #[20], #[], .ret 20⟩

def hasBlock (f : Func) (b : Block) : Prop := findBlock? f.blocks.toList b.id = some b
instance (f : Func) (b : Block) : Decidable (hasBlock f b) := by unfold hasBlock; infer_instance

structure Shape (p : Program) (skip next : Func) : Prop where
  entryArgs : p.entry.params = #[0]
  head : hasBlock p.entry headBlock
  opcode : hasBlock p.entry opcodeBlock
  empty : hasBlock p.entry rejectEmpty
  callSkip : findHelper? p.helpers.toList "fn_0_" = some skip
  skipArgs : skip.params = #[0,1]
  beginWalk : hasBlock skip start
  loop : hasBlock skip testCount
  advance : hasBlock skip iterate
  done : hasBlock skip finish
  callNext : findHelper? p.helpers.toList "fn_1_" = some next
  nextArgs : next.params = #[0]
  mark : hasBlock next marker
  full : hasBlock next stride

def checkWalk (prog : Program) : Bool :=
  match findHelper? prog.helpers.toList "fn_0_", findHelper? prog.helpers.toList "fn_1_" with
  | some s, some n =>
    decide (prog.entry.params = #[0] ∧ hasBlock prog.entry headBlock ∧ hasBlock prog.entry opcodeBlock ∧
      hasBlock prog.entry rejectEmpty ∧
      s.params = #[0,1] ∧ hasBlock s start ∧ hasBlock s testCount ∧ hasBlock s iterate ∧
      hasBlock s finish ∧ n.params = #[0] ∧ hasBlock n marker ∧ hasBlock n stride)
  | _, _ => false

theorem checkedShape (ok : checkWalk p = true) : ∃ s n, Shape p s n := by
  unfold checkWalk at ok
  split at ok
  · rename_i s n hs hn
    obtain ⟨a,b,c,z,d,e,f,g,h,i,j,k⟩ := of_decide_eq_true ok
    exact ⟨s, n, a, b, c, z, hs, d, e, f, g, h, hn, i, j, k⟩
  · contradiction

variable {skip next : Func}

def enter (f : Func) (b : Block) (st : IRState) (host : SvmMeta) : IRCursor :=
  ⟨f, b.id, b.stmts.toList, st, host⟩

/-- A call on any full slot reads the marker and exactly one length word.
    The marker determines which branch is taken. The result is the next boundary. -/
theorem nextChecked (code : Shape p skip next) (st : IRState) (host : SvmMeta)
    (headers : l.InitHeadersIntact st.mem) (i : Nat)
    (atSlot : AtBoundary l i (st.vregs 0)) (before : i < l.slots.length) :
    ∃ ret v, Checked p l (enter next marker st host) ret ∧ ret.Ret v st.mem host ∧
      AtBoundary l (i+1) v := by
  obtain ⟨first, len, tag, moved⟩ := Cursor.step headers atSlot before
  refine ⟨_, _, .plain rfl rfl rfl ?_ (.jump (args := #[]) (id := 2) rfl code.mark ?_ code.full rfl
    (.plain rfl rfl rfl ?_ (.plain rfl rfl rfl trivial
      (.plain rfl rfl rfl trivial (.plain rfl rfl rfl trivial (.stop _)))))),
    ⟨rfl, _, code.full, ?_, rfl, rfl⟩, moved⟩
  · change AccountDataAccessInBounds _ (st.vregs 0 + 0) 1
    rw [UInt64.add_zero]
    exact first
  · change (if CmpOp.ne.evalU64 (loadBytes st.mem (st.vregs 0 + 0) .b1) 255
        then IRTermResult.jump 1 #[] else IRTermResult.jump 2 #[]) = _
    rw [UInt64.add_zero, tag]
    rfl
  · exact len
  · rfl

private def nextState (next : Func) (st : IRState) : IRState :=
  initFuncIRState next [st.vregs 2] st.mem (st.stackPtr + 4096) st.rodataBase st.rodataBytes

private def updated (st : IRState) (v : UInt64) : IRState :=
  LeanSVM.Compiler.LowerProofs.bindBlockParams #[2,3] #[6,8]
    ((hostResult st (some 6) v st.mem).setVReg 8 (evalBinImm .add64 (st.vregs 3) (-1)))

/-- The back edge maintains both the serialized account index and the number
    remaining. No fixed arity, loop unrolling limit or guessed helper return. -/
theorem loopChecked (code : Shape p skip next) (st : IRState) (host : SvmMeta)
    (headers : l.InitHeadersIntact st.mem) (i n : Nat) (atSlot : AtBoundary l i (st.vregs 2))
    (count : (st.vregs 3).toNat = n) (total : i + n = l.slots.length) :
    ∃ ret, Checked p l (enter skip testCount st host) ret ∧ ret.Ret (l.ixBase - 8) st.mem host := by
  induction n generalizing i st with
  | zero =>
    have hz : st.vregs 3 = 0 := UInt64.toNat_inj.mp count
    have last := Cursor.finish (layout := l) (p := st.vregs 2) (by simpa [← total] using atSlot)
    refine ⟨_, .jump (args := #[2]) (id := 15) rfl code.loop ?_ code.done rfl (.stop _),
      ⟨rfl, _, code.done, ?_, rfl, rfl⟩⟩
    · change (if CmpOp.ne.evalU64 (st.vregs 3) 0 then IRTermResult.jump 2 #[]
        else IRTermResult.jump 15 #[2]) = _
      rw [hz]
      rfl
    · change IRTermResult.ret (st.vregs 2) = _
      rw [last]
  | succ n ih =>
    have nz : st.vregs 3 ≠ 0 := by
      intro h
      rw [h] at count
      exact Nat.succ_ne_zero n count.symm
    have dec : (st.vregs 3 - 1).toNat = n := by
      have lo : (1 : UInt64) ≤ st.vregs 3 := UInt64.le_iff_toNat_le.mpr (by
        rw [count]
        exact Nat.succ_le_succ (Nat.zero_le _))
      rw [UInt64.toNat_sub_of_le _ _ lo, count]
      rfl
    have arg : (nextState next st).vregs 0 = st.vregs 2 := by
      unfold nextState initFuncIRState
      rw [code.nextArgs]
      rfl
    obtain ⟨ret, v, run, result, moved⟩ := nextChecked code (nextState next st) host
      (l := l) (by simpa [nextState, initFuncIRState] using headers) i (arg.symm ▸ atSlot) (by omega)
    have memory : (nextState next st).mem = st.mem := by simp [nextState, initFuncIRState]
    rw [memory] at result
    obtain ⟨out, rest, final⟩ := ih (updated st v) headers (i + 1) moved
      (by change (st.vregs 3 + (-1 : UInt64)).toNat = n; rw [← UInt64.sub_eq_add_neg, dec]) (by omega)
    refine ⟨out, .jump (args := #[]) (id := 2) rfl code.loop ?_ code.advance rfl
      (.call rfl code.callNext ?_ code.mark run result
        (.plain rfl rfl rfl trivial (.jump rfl code.advance rfl code.loop rfl ?_))), final⟩
    · change (if CmpOp.ne.evalU64 (st.vregs 3) 0 then IRTermResult.jump 2 #[]
        else IRTermResult.jump 15 #[2]) = _
      simp [CmpOp.evalU64, nz]
    · rw [code.nextArgs]
      rfl
    · exact rest

theorem throughSkip (code : Shape p skip next) (st : IRState) (host : SvmMeta)
    (headers : l.InitHeadersIntact st.mem) (base : st.vregs 0 = l.inputBase + 8)
    (count : st.vregs 1 = UInt64.ofNat l.slots.length) :
    ∃ ret, Checked p l (enter skip start st host) ret ∧ ret.Ret (l.ixBase - 8) st.mem host := by
  let state := LeanSVM.Compiler.LowerProofs.bindBlockParams #[2,3] #[0,1] st
  have hlen : (state.vregs 3).toNat = l.slots.length := by
    change (st.vregs 1).toNat = _
    rw [count]
    exact Nat.mod_eq_of_lt l.hNumLt
  have hbase : AtBoundary l 0 (state.vregs 2) := by
    change AtBoundary l 0 (st.vregs 0)
    rw [base]
    exact Cursor.first _
  obtain ⟨ret, run, result⟩ := loopChecked code state host headers 0 _ hbase hlen (Nat.zero_add _)
  exact ⟨ret, .jump rfl code.beginWalk rfl code.loop rfl run, result⟩

private def skipState (skip : Func) (st : IRState) : IRState :=
  initFuncIRState skip [st.vregs 0 + 8, loadBytes st.mem (st.vregs 0 + 0) .b8]
    st.mem (st.stackPtr + 4096) st.rodataBase st.rodataBytes

private theorem throughLength (code : Shape p skip next) (st : IRState) (host : SvmMeta)
    (headers : l.InitHeadersIntact st.mem) (words : l.IxHeadersIntact st.mem)
    (base : st.vregs 0 = l.inputBase) :
    ∃ out, Checked p l (enter p.entry headBlock st host) ⟨p.entry, 0, [], out, host⟩ ∧
      out.mem = st.mem ∧ out.vregs 4 = l.ixBase - 8 ∧
      out.vregs 5 = UInt64.ofNat l.ixLen ∧ out.vregs 8 = 12884901888 ∧ out.vregs 0 = st.vregs 0 := by
  let ss := skipState skip st
  have mem : ss.mem = st.mem := by simp [ss, skipState, initFuncIRState]
  have arg0 : ss.vregs 0 = l.inputBase + 8 := by
    unfold ss skipState initFuncIRState
    rw [code.skipArgs, base]
    rfl
  have arg1 : ss.vregs 1 = UInt64.ofNat l.slots.length := by
    unfold ss skipState initFuncIRState
    rw [code.skipArgs, base, UInt64.add_zero, words.1]
    rfl
  obtain ⟨ret, run, result⟩ := throughSkip code ss host (l := l) (mem.symm ▸ headers) arg0 arg1
  rw [mem] at result
  obtain ⟨cnt, len⟩ := Cursor.framing l st.mem
  refine ⟨_, .plain rfl rfl rfl ?_ (.plain rfl rfl rfl trivial
    (.call rfl code.callSkip ?_ code.beginWalk run result
      (.plain rfl rfl rfl ?_ (.plain rfl rfl rfl trivial (.stop _))))),
    rfl, rfl, ?_, rfl, rfl⟩
  · change AccountDataAccessInBounds _ (st.vregs 0 + 0) 8
    rw [base, UInt64.add_zero]
    exact cnt
  · rw [code.skipArgs]
    rfl
  · change AccountDataAccessInBounds _ (l.ixBase - 8 + 0) 8
    rw [UInt64.add_zero]
    exact len
  · change loadBytes st.mem (l.ixBase - 8 + 0) .b8 = _
    rw [UInt64.add_zero, words.2]

/-- The empty input returns the compiler's invalid-instruction error. Otherwise
    execution has reached the opcode switch and read the first instruction byte. -/
def Parsed (p : Program) (l : DataLenLayout) (x : Input) (out : IRCursor) : Prop :=
  (l.ixLen = 0 ∧ out.Ret 12884901888 x.initMem x.hostState) ∨
  (0 < l.ixLen ∧ out.func = p.entry ∧ out.bid = 2 ∧ out.stmts = [] ∧
   out.st.mem = x.initMem ∧ out.env = x.hostState ∧
   out.st.vregs 0 = x.ptr ∧ out.st.vregs 8 = 12884901888 ∧
   out.st.vregs 4 = l.ixBase - 8 ∧ out.st.vregs 5 = UInt64.ofNat l.ixLen ∧
   out.st.vregs 10 = loadBytes x.initMem l.ixBase .b1)

/-- All reads up to the opcode switch of this exact optimized entry, including
    both helper bodies. No minimum account count is needed for this prefix. -/
theorem walkSound (ok : checkWalk p = true) (x : Input)
    (base : x.ptr = l.inputBase) (headers : l.InitHeadersIntact x.initMem)
    (words : l.IxHeadersIntact x.initMem) :
    findBlock? p.entry.blocks.toList 0 = some headBlock ∧
    ∃ out, Checked p l (initCursor p x headBlock) out ∧ Parsed p l x out := by
  obtain ⟨s, n, code⟩ := checkedShape ok
  let st := (initCursor p x headBlock).st
  have mem : st.mem = x.initMem := by simp [st, initCursor, initFuncIRState]
  have arg : st.vregs 0 = l.inputBase := by
    change (initFuncIRState p.entry [x.ptr] _ _ _ _).vregs 0 = _
    unfold initFuncIRState
    rw [code.entryArgs, base]
    rfl
  obtain ⟨after, run, hm, ptr, len, err, input⟩ := throughLength code st x.hostState (l := l)
    (mem.symm ▸ headers) (mem.symm ▸ words) arg
  rw [mem] at hm
  refine ⟨code.head, ?_⟩
  by_cases empty : l.ixLen = 0
  · refine ⟨_, run.trans (.jump (id := 212) (args := #[8]) rfl code.head ?_ code.empty rfl (.stop _)),
      .inl ⟨empty, rfl, _, code.empty, ?_, ?_, rfl⟩⟩
    · change (if CmpOp.ult.evalU64 (after.vregs 5) 1 then IRTermResult.jump 212 #[8]
        else IRTermResult.jump 2 #[]) = _
      rw [len, empty]
      rfl
    · change IRTermResult.ret (after.vregs 8) = _
      rw [err]
    · exact hm
  · have atByte : after.vregs 4 + 8 = l.ixBase := by rw [ptr, UInt64.sub_add_cancel]
    have safe : AccountDataAccessInBounds (l.liveRegions x.initMem) l.ixBase 1 := by
      apply access_in_bounds_of_disjoint
      intro slot h
      right
      rw [slot.dataPtr_toNat]
      have := l.hIxDisj slot h
      omega
    refine ⟨_, run.trans (.jump (id := 2) (args := #[]) rfl code.head ?_ code.opcode rfl
      (.plain rfl rfl rfl ?_ (.stop _))), .inr ⟨Nat.pos_of_ne_zero empty, rfl, rfl, rfl,
        ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · change (if CmpOp.ult.evalU64 (after.vregs 5) 1 then IRTermResult.jump 212 #[8]
        else IRTermResult.jump 2 #[]) = _
      have wide : ¬ (UInt64.ofNat l.ixLen < 1) := by
        rw [UInt64.lt_iff_toNat_lt]
        change ¬ l.ixLen % (2 ^ 64) < 1
        rw [Nat.mod_eq_of_lt l.hIxLen]
        omega
      rw [len]
      simp [CmpOp.evalU64, wide]
    · change AccountDataAccessInBounds (l.liveRegions after.mem) (after.vregs 4 + 8) 1
      rw [atByte, hm]
      exact safe
    · exact hm
    · exact input.trans (arg.trans base.symm)
    · exact err
    · exact ptr
    · exact len
    · change loadBytes after.mem (after.vregs 4 + 8) .b1 = _
      rw [atByte, hm]

/-- Specialize to the existing ABI contract and expose the actual execution
    alongside the memory checks. No claim is made about subsequent handlers. -/
theorem checkedEntry {cert : DataLenBoundsCert} {x : Input} (ok : checkWalk p = true)
    (valid : ValidDataLenEntryState cert l p x) :
    findBlock? p.entry.blocks.toList 0 = some headBlock ∧
    ∃ out, IRSegs p (initCursor p x headBlock) out ∧
      Checked p l (initCursor p x headBlock) out ∧ Parsed p l x out := by
  obtain ⟨found, out, steps, result⟩ := walkSound ok x valid.hInputPtr valid.hHeaders valid.hIxHeaders
  exact ⟨found, out, steps.run, steps, result⟩

end Percolator.Futarchy.Optimized
