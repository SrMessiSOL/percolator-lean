import Percolator.Verify.FutarchyWalkIR

/-!
# Exact account counts at the optimized helper boundary

Each handler starts by loading the number of accounts. Before the body can
access a single account, the count must match. Check both rejection paths,
including their return tag and code, in the optimized program itself.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 1200000
variable {p : Program} {l : DataLenLayout} {f : Func}

namespace Arity

/-- Register allocation and error block number vary across the compiled rows. -/
structure Pattern where
  reg : VReg
  bad : BlockId
  keep : Bool

def candidates : List Pattern :=
  [⟨1,1,false⟩, ⟨1,1,true⟩, ⟨1,2,false⟩, ⟨1,2,true⟩, ⟨5,2,false⟩, ⟨5,3,false⟩]

def minBlock (r : Pattern) (n : Int32) : Block :=
  ⟨0, #[], if r.keep then #[.load .b8 r.reg 0 0, .constImm 2 (signExt32 n)]
            else #[.load .b8 r.reg 0 0],
    .brCmpImm .ult r.reg n r.bad #[] (r.bad + 1) #[]⟩

def maxBlock (r : Pattern) (n : Int32) : Block :=
  ⟨r.bad+1, #[], #[], .brCmpImm .ugt r.reg n (r.bad+2) #[] (r.bad+3) #[]⟩

def failBlock (pc reg : Nat) (code : UInt64) : Block :=
  ⟨pc, #[], #[.constImm reg code, .constImm (reg+1) 1], .retTagWord (reg+1) reg⟩

def shortBlock (r : Pattern) := failBlock r.bad (r.reg+3) 47244640256
def longBlock (r : Pattern) := failBlock (r.bad+2) (r.reg+6) 8589934592

def fits (f : Func) (n : Int32) (r : Pattern) : Bool :=
  decide (r.reg ≠ 2 ∧ r.reg ≠ 0 ∧ f.params = #[0] ∧
    hasBlock f (minBlock r n) ∧ hasBlock f (shortBlock r) ∧
    hasBlock f (maxBlock r n) ∧ hasBlock f (longBlock r)) &&
    match findBlock? f.blocks.toList (r.bad + 3) with
    | some b => b.params.isEmpty && b.id == r.bad + 3
    | none => false

private theorem failed {pc reg : Nat} {value : UInt64} (st : IRState) (e : SvmMeta)
    (block : hasBlock f (failBlock pc reg value)) :
    ∃ out, Checked p l (enter f (failBlock pc reg value) st e) out ∧
      out.RetTagWord 1 value st.mem e := by
  refine ⟨_, .plain rfl rfl rfl trivial (.plain rfl rfl rfl trivial (.stop _)),
    rfl, _, block, ?_, rfl, rfl⟩
  change IRTermResult.retTagWord (((st.setVReg reg value).setVReg (reg+1) 1).vregs (reg+1))
    (((st.setVReg reg value).setVReg (reg+1) 1).vregs reg) = _
  rw [IRState.setVReg_same, IRState.setVReg_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self reg)), IRState.setVReg_same]

private theorem readCount {r : Pattern} {n : Int32} (ne : r.reg ≠ 2) (nz : r.reg ≠ 0)
    (st : IRState) (e : SvmMeta) (words : l.IxHeadersIntact st.mem)
    (base : st.vregs 0 = l.inputBase) :
    ∃ out, Checked p l (enter f (minBlock r n) st e) ⟨f,0,[],out,e⟩ ∧
      out.mem = st.mem ∧ out.vregs 0 = l.inputBase ∧ out.vregs r.reg = UInt64.ofNat l.slots.length := by
  have read := (Cursor.framing l st.mem).1
  have val : loadBytes st.mem (st.vregs 0 + 0) .b8 = UInt64.ofNat l.slots.length := by
    rw [base, UInt64.add_zero, words.1]
  have safe : AccountDataAccessInBounds (l.liveRegions st.mem) (st.vregs 0 + 0) 8 := by
    rw [base, UInt64.add_zero]
    exact read
  unfold enter minBlock
  split
  · refine ⟨_, .plain rfl rfl rfl safe (.plain rfl rfl rfl trivial (.stop _)), rfl, ?_, ?_⟩
    · change (((st.setVReg r.reg _).setVReg 2 _).vregs 0) = _
      rw [IRState.setVReg_ne _ _ _ _ (by decide), IRState.setVReg_ne _ _ _ _ (Ne.symm nz), base]
    · change (((st.setVReg r.reg _).setVReg 2 _).vregs r.reg) = _
      rw [IRState.setVReg_ne _ _ _ _ ne, IRState.setVReg_same]
      exact val
  · refine ⟨_, .plain rfl rfl rfl safe (.stop _), rfl, ?_, ?_⟩
    · change (st.setVReg r.reg _).vregs 0 = _
      rw [IRState.setVReg_ne _ _ _ _ (Ne.symm nz), base]
    · change (st.setVReg r.reg _).vregs r.reg = _
      rw [IRState.setVReg_same]
      exact val

def Guarded (l : DataLenLayout) (f : Func) (n : Int32) (r : Pattern)
    (st : IRState) (e : SvmMeta) (out : IRCursor) : Prop :=
  (l.slots.length < (signExt32 n).toNat ∧ out.RetTagWord 1 47244640256 st.mem e) ∨
  ((signExt32 n).toNat < l.slots.length ∧ out.RetTagWord 1 8589934592 st.mem e) ∨
  ((signExt32 n).toNat = l.slots.length ∧ ∃ b state,
    findBlock? f.blocks.toList (r.bad + 3) = some b ∧ out = enter f b state e ∧
    state.mem = st.mem ∧ state.vregs 0 = l.inputBase)

/-- Too few or too many accounts return the actual error pair. At equality
    the continuation is the first block after the two comparisons. -/
theorem guarded {r : Pattern} {n : Int32} (ok : fits f n r = true)
    (st : IRState) (e : SvmMeta) (words : l.IxHeadersIntact st.mem)
    (base : st.vregs 0 = l.inputBase) :
    hasBlock f (minBlock r n) ∧
    ∃ out, Checked p l (enter f (minBlock r n) st e) out ∧ Guarded l f n r st e out := by
  obtain ⟨checks, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ne, nz, _, entry, short, upper, long⟩ := of_decide_eq_true checks
  obtain ⟨s, run, mem, ptr, val⟩ := readCount (p := p) (f := f) (n := n) ne nz st e words base
  have num : (s.vregs r.reg).toNat = l.slots.length := by rw [val]; exact Nat.mod_eq_of_lt l.hNumLt
  refine ⟨entry, ?_⟩
  by_cases lt : s.vregs r.reg < signExt32 n
  · obtain ⟨out, rest, ret⟩ := failed (p := p) (l := l) s e short
    rw [mem] at ret
    refine ⟨out, run.trans (.jump (args := #[]) (id := r.bad) rfl entry ?_ short rfl rest),
      .inl ⟨num ▸ UInt64.lt_iff_toNat_lt.mp lt, ret⟩⟩
    change (if CmpOp.ult.evalU64 (s.vregs r.reg) (signExt32 n)
      then IRTermResult.jump r.bad #[] else IRTermResult.jump (r.bad+1) #[]) = _
    simp [CmpOp.evalU64, lt]
  have next : Checked p l (enter f (minBlock r n) st e) (enter f (maxBlock r n) s e) := by
    refine run.trans (.jump (args := #[]) (id := r.bad+1) rfl entry ?_ upper rfl (.stop _))
    change (if CmpOp.ult.evalU64 (s.vregs r.reg) (signExt32 n)
      then IRTermResult.jump r.bad #[] else IRTermResult.jump (r.bad+1) #[]) = _
    simp [CmpOp.evalU64, lt]
  by_cases gt : s.vregs r.reg > signExt32 n
  · obtain ⟨out, rest, ret⟩ := failed (p := p) (l := l) s e long
    rw [mem] at ret
    refine ⟨out, next.trans (.jump (args := #[]) (id := r.bad+2) rfl upper ?_ long rfl rest),
      .inr (.inl ⟨num ▸ UInt64.lt_iff_toNat_lt.mp gt, ret⟩)⟩
    change (if CmpOp.ugt.evalU64 (s.vregs r.reg) (signExt32 n)
      then IRTermResult.jump (r.bad+2) #[] else IRTermResult.jump (r.bad+3) #[]) = _
    simp [CmpOp.evalU64, gt]
  split at pass
  · rename_i b found
    obtain ⟨empty, id⟩ := Bool.and_eq_true_iff.mp pass
    have params : b.params = #[] := by simpa using empty
    have eq : s.vregs r.reg = signExt32 n := by
      apply UInt64.toNat_inj.mp
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun h => gt (UInt64.lt_iff_toNat_lt.mpr h))
      · exact Nat.le_of_not_gt (fun h => lt (UInt64.lt_iff_toNat_lt.mpr h))
    refine ⟨_, next.trans (.jump (args := #[]) (id := r.bad+3) rfl upper ?_ found ?_ (.stop _)),
      .inr (.inr ⟨by rw [← eq, num], b, s, found, ?_, mem, ptr⟩)⟩
    · change (if CmpOp.ugt.evalU64 (s.vregs r.reg) (signExt32 n)
        then IRTermResult.jump (r.bad+2) #[] else IRTermResult.jump (r.bad+3) #[]) = _
      simp [CmpOp.evalU64, gt]
    · rw [params]; rfl
    · unfold enter
      rw [params, eq_of_beq id]
      rfl
  · contradiction

def count (op : UInt64) : Int32 :=
  match op with
  | 0 | 1 | 16 | 18 | 19 => 2
  | 2 | 25 => 7
  | 3 | 4 | 5 | 22 => 12
  | 6 | 7 | 8 | 23 | 24 | 29 => 10
  | 9 | 10 | 26 => 6
  | 11 => 11
  | 12 | 28 => 8
  | 13 | 14 => 14
  | 15 => 26
  | 17 => 5
  | 20 => 4
  | 21 => 3
  | 27 => 9
  | _ => 0

def accepts (f : Func) (op : UInt64) : Bool :=
  candidates.any (fits f (count op))

theorem accepted {op : UInt64} (ok : accepts f op = true)
    (st : IRState) (e : SvmMeta) (words : l.IxHeadersIntact st.mem)
    (base : st.vregs 0 = l.inputBase) :
    ∃ r out, hasBlock f (minBlock r (count op)) ∧
      Checked p l (enter f (minBlock r (count op)) st e) out ∧ Guarded l f (count op) r st e out := by
  obtain ⟨r, _, fits⟩ := List.any_eq_true.mp ok
  obtain ⟨entry, out, path, result⟩ := guarded (p := p) fits st e words base
  exact ⟨r, out, entry, path, result⟩

end Arity
end Percolator.Futarchy.Optimized
