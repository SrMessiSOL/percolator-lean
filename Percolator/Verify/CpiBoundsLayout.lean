import Percolator.Verify.CpiBoundsSpans

/-! Exact entry register contracts for the eight post-CPI paths which need pointers. -/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds.Spans
open LeanSVM.Compiler.DataLenBounds
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

theorem header {l : DataLenLayout} {i : Nat} {s : SlotLayout} (h : l.slots[i]? = some s) :
    Span l s.basePtr 88 := by
  intro m off w _ fits
  have e := l.hIxDisj s (List.mem_of_getElem? h)
  have top := l.hProgNW
  apply access_in_bounds_of_header h
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem programId (l : DataLenLayout) : Span l (l.ixBase + UInt64.ofNat l.ixLen) 32 := by
  intro _ off w _ fits
  have top := l.hProgNW
  apply access_in_bounds_of_disjoint
  intro s hs
  have bound := l.hIxDisj s hs
  right
  rw [s.dataPtr_toNat, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt l.hIxLen, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

inductive Source where
  | headerAt (i : Nat)
  | keyAt (i : Nat)
  | program
  | scalar

def Source.width : Source → Nat
  | .headerAt _ => 88
  | .keyAt _ | .program => 32
  | .scalar => 0

def Source.denotes (l : DataLenLayout) (v : UInt64) : Source → Prop
  | .headerAt i => ∃ s, l.slots[i]? = some s ∧ v = s.basePtr
  | .keyAt i => ∃ s, l.slots[i]? = some s ∧ v = s.basePtr + 8
  | .program => v = l.ixBase + UInt64.ofNat l.ixLen
  | .scalar => True

theorem fromSource {l : DataLenLayout} {v : UInt64} {src : Source} (h : src.denotes l v) :
    Span l v src.width := by
  cases src with
  | headerAt i =>
    obtain ⟨s, eq, rfl⟩ := h
    exact header eq
  | keyAt i =>
    obtain ⟨s, eq, rfl⟩ := h
    have key : Span l (s.basePtr + 8) 80 := shift (header eq) 8
    intro m off w pos fits
    change off.toNat + w ≤ 32 at fits
    exact key m off w pos (by omega)
  | program =>
    change v = _ at h
    rw [h]
    exact programId l
  | scalar => exact empty _ _

def source (f : Func) (b : Block) (r : VReg) : Source :=
  if f.name == "Percolator.Futarchy.Seed.activate" && b.id == 192 then
    match r with
    | 23 => .headerAt 2
    | 31 => .headerAt 4
    | 39 => .headerAt 6
    | 267 => .keyAt 7
    | _ => .scalar
  else if f.name == "Percolator.Futarchy.Live.exchange" && b.id == 658 then
    if r == 170 then .program
    else if r == 836 then .keyAt 7
    else if [20,36,40,84,88,92,96,100,104,108,112,116].contains r then
      .headerAt ((r - 16) / 4)
    else .scalar
  else if f.name == "Percolator.Futarchy.Live.exchange" && b.id == 676 then
    if r == 40 then .headerAt 6 else .scalar
  else if (f.name == "Percolator.Futarchy.Claims.split" && b.id == 198) ||
          (f.name == "Percolator.Futarchy.Claims.merge" && b.id == 198) ||
          (f.name == "Percolator.Futarchy.Claims.redeem" && b.id == 192) then
    if [24,48,52,56,60].contains r then .headerAt ((r - 16) / 4) else .scalar
  else if (f.name == "Percolator.Futarchy.Claims.merge" && b.id == 213) ||
          (f.name == "Percolator.Futarchy.Claims.redeem" && b.id == 207) then
    if r == 60 then .headerAt 11 else .scalar
  else .scalar

def entry (f : Func) (b : Block) : Env := fun r => (source f b r).width

theorem entryHolds {f : Func} {b : Block} {l : DataLenLayout} {st : IRState}
    (orig : ∀ r, (source f b r).denotes l (st.vregs r)) :
    Holds l (entry f b) st := fun r => fromSource (orig r)

open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.AllocBound
/-- Instantiates the continuation hypotheses from the pinned reachability
    relation for allocation and concrete serialized slot bases in the
    transfer vector. Only these four table entries need pointer metadata. -/
theorem originsOfLayout {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {l : DataLenLayout} {a : IRCursor}
    (checked : checkArena p = true) (init : loadBytes x.initMem stackCell .b8 = 0)
    (valid : validateProgramRefinement p ec hs = true) (kept : CellKept p ec hs x)
    (linked : ∀ c, IRReachWithCalls p a c → ∀ r size rest, c.stmts = .alloc r size :: rest →
      ∃ fc d saved, Reach p ec hs x c.func fc d saved (.stmts c.stmts) c.st c.env)
    (headers : ∀ c, IRReachWithCalls p a c → ∀ sz dst r off rest,
      c.stmts = .load sz dst r off :: rest → vector c.func sz r off = true →
      ∃ (i : Nat) (s : SlotLayout), l.slots[i]? = some s ∧
        loadBytes c.st.mem (c.st.vregs r + signExt16 off) sz = s.basePtr) :
    Origins p l a := by
  constructor
  · intro c path r sz rest eq
    obtain ⟨_, _, _, reached⟩ := linked c path r sz rest eq
    simp only [checkArena, Bool.and_eq_true] at checked
    have limit := (alloc_stays_above_frames_of_validated
      checked.1 checked.2 init valid kept reached).2
    have cell : stackCell.toNat = 8590196728 := by decide
    unfold frameTop taken at limit
    unfold Counter
    omega
  · intro c path sz dst r off rest eq isPtr
    obtain ⟨_, _, slot, addr⟩ := headers c path sz dst r off rest eq isPtr
    rw [addr]
    exact header slot

/-- The check run by the replay driver is for a specific instruction
    suffix. Neither its input register addresses nor its table entries
    are supplied as data to the Boolean check. -/
theorem checkedContinuation {p : Program} {l : DataLenLayout} {f : Func} {b : Block} {i : Nat}
    {st : IRState} {host nextHost : SvmMeta} {c : IRCursor}
    {dst : Option VReg} {args : Array VReg} {rv : UInt64} {mem : UInt64 → UInt8}
    (ok : check p f b i dst args (entry f b) = true)
    (addresses : ∀ r, (source f b r).denotes l ((hostResult st dst rv mem).vregs r))
    (origins : Origins p l ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩)
    (call : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs st args)
      st.mem host = some (rv, mem, nextHost))
    (path : IRReachWithCalls p ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩ c) :
    IRStep p ⟨f, b.id, b.stmts.toList.drop i, st, host⟩
      ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩ ∧
    ∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (l.liveRegions c.st.mem) c.st s :=
  siteSound ok (entryHolds addresses) origins call path

end Percolator.Verify.CpiBounds.Spans
