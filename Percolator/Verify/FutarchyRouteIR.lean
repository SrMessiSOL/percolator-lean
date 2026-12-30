import Percolator.Verify.FutarchyWalkIR

/-!
# Routing the optimized instruction byte

Check the exact comparisons and tagged-call blocks of the optimized
dispatcher. No instruction reads memory between the opcode load and the
selected call. The proof ends at the call, before its helper executes.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

variable {p : Program} {l : DataLenLayout} {x : Input} {c : IRCursor}

structure Route where
  opcode : UInt64
  label : String
  tag : VReg
  word : VReg
  bid : BlockId
  err : BlockId
  deriving Repr, DecidableEq

-- Opcode zero is tested in the block that also loads the instruction byte.
private def initialRoute : Route := ⟨0, "fn_63_", 245, 246, 4, 209⟩

private def laterRoutes : List Route :=
  [⟨1, "fn_62_", 239, 240, 6, 204⟩,
   ⟨2, "fn_61_", 233, 234, 8, 199⟩,
   ⟨3, "fn_60_", 227, 228, 10, 194⟩,
   ⟨4, "fn_59_", 221, 222, 12, 189⟩,
   ⟨5, "fn_56_", 215, 216, 14, 184⟩,
   ⟨6, "fn_55_", 209, 210, 16, 179⟩,
   ⟨7, "fn_54_", 203, 204, 18, 174⟩,
   ⟨8, "fn_53_", 197, 198, 20, 169⟩,
   ⟨9, "fn_52_", 191, 192, 22, 164⟩,
   ⟨10, "fn_51_", 185, 186, 24, 159⟩,
   ⟨11, "fn_50_", 179, 180, 26, 154⟩,
   ⟨12, "fn_48_", 173, 174, 28, 149⟩,
   ⟨13, "fn_47_", 167, 168, 30, 144⟩,
   ⟨14, "fn_46_", 161, 162, 32, 139⟩,
   ⟨15, "fn_38_", 155, 156, 34, 134⟩,
   ⟨16, "fn_37_", 149, 150, 36, 129⟩,
   ⟨17, "fn_29_", 143, 144, 38, 124⟩,
   ⟨18, "fn_27_", 137, 138, 40, 119⟩,
   ⟨19, "fn_24_", 131, 132, 42, 114⟩,
   ⟨20, "fn_23_", 125, 126, 44, 109⟩,
   ⟨21, "fn_22_", 119, 120, 46, 104⟩,
   ⟨22, "fn_21_", 113, 114, 48, 99⟩,
   ⟨23, "fn_20_", 107, 108, 50, 94⟩,
   ⟨24, "fn_19_", 101, 102, 52, 89⟩,
   ⟨25, "fn_18_", 95, 96, 54, 84⟩,
   ⟨26, "fn_15_", 89, 90, 56, 79⟩,
   ⟨27, "fn_10_", 83, 84, 58, 74⟩,
   ⟨28, "fn_9_", 77, 78, 60, 69⟩,
   ⟨29, "fn_2_", 71, 72, 62, 64⟩]

def routes : List Route := initialRoute :: laterRoutes

theorem routes_complete : routes.map Route.opcode = (List.range 30).map UInt64.ofNat := by
  decide

def Route.invoke (r : Route) : Block :=
  ⟨r.bid, #[], #[.callTagWord r.tag r.word r.label #[0]], .brCmpImm .eq r.tag 0 63 #[] r.err #[]⟩

private def missTarget : List Route → BlockId
  | [] => 212
  | q :: _ => q.bid - 3

private def missArgs : List Route → Array VReg
  | [] => #[8]
  | _ :: _ => #[]

private def branch (r : Route) (rs : List Route) : Term :=
  .brCmpImm .ne 10 r.opcode.toUInt32.toInt32 (missTarget rs) (missArgs rs) r.bid #[]

private def laterTest (r : Route) (rs : List Route) : Block :=
  ⟨r.bid - 3, #[], #[], branch r rs⟩

private def checkHandler (p : Program) (r : Route) : Bool :=
  match findHelper? p.helpers.toList r.label with
  | some f => decide (hasBlock p.entry r.invoke ∧ f.params = #[0] ∧
      signExt32 r.opcode.toUInt32.toInt32 = r.opcode)
  | none => false

private def checkLater (p : Program) : List Route → Bool
  | [] => true
  | r :: rs => decide (hasBlock p.entry (laterTest r rs)) && checkHandler p r && checkLater p rs

/-- `checkWalk` checks the first branch and the shared rejection block. -/
def checkRoutes (p : Program) : Bool :=
  checkHandler p initialRoute && checkLater p laterRoutes

private theorem handlerFacts {r : Route} (ok : checkHandler p r = true) :
    hasBlock p.entry r.invoke ∧ signExt32 r.opcode.toUInt32.toInt32 = r.opcode ∧
    ∃ f, findHelper? p.helpers.toList r.label = some f ∧ f.params = #[0] := by
  unfold checkHandler at ok
  split at ok
  · rename_i f found
    obtain ⟨block, args, imm⟩ := of_decide_eq_true ok
    exact ⟨block, imm, f, found, args⟩
  · contradiction

/-- Only an empty or unrecognized instruction can take the error exit.
    Otherwise the selected call still points at the serialized transaction. -/
def Routed (p : Program) (l : DataLenLayout) (x : Input) (out : IRCursor) : Prop :=
  ((l.ixLen = 0 ∨ ∀ r ∈ routes, r.opcode ≠ loadBytes x.initMem l.ixBase .b1) ∧
    out.Ret 12884901888 x.initMem x.hostState) ∨
  (0 < l.ixLen ∧ out.func = p.entry ∧ out.st.mem = x.initMem ∧ out.env = x.hostState ∧
   out.st.vregs 0 = x.ptr ∧ ∃ r ∈ routes,
    r.opcode = loadBytes x.initMem l.ixBase .b1 ∧ out.bid = r.bid ∧
    out.stmts = [.callTagWord r.tag r.word r.label #[0]] ∧
    ∃ f, findHelper? p.helpers.toList r.label = some f ∧ f.params = #[0])

private def testing (p : Program) (b : Block) (st : IRState) (host : SvmMeta) : IRCursor :=
  ⟨p.entry, b.id, [], st, host⟩

private theorem follow (r : Route) (rs : List Route) (b : Block)
    (empty : hasBlock p.entry rejectEmpty)
    (found : hasBlock p.entry b) (test : b.term = branch r rs)
    (current : checkHandler p r = true) (later : checkLater p rs = true)
    (members : ∀ a ∈ r :: rs, a ∈ routes)
    (cover : ∀ a ∈ routes, a.opcode = loadBytes x.initMem l.ixBase .b1 → a ∈ r :: rs)
    (st : IRState) (host : SvmMeta) (len : 0 < l.ixLen)
    (mem : st.mem = x.initMem) (env : host = x.hostState)
    (input : st.vregs 0 = x.ptr) (err : st.vregs 8 = 12884901888)
    (op : st.vregs 10 = loadBytes x.initMem l.ixBase .b1) :
    ∃ out, Checked p l (testing p b st host) out ∧ Routed p l x out := by
  obtain ⟨invoke, immediate, helper⟩ := handlerFacts current
  by_cases hit : st.vregs 10 = r.opcode
  · have jump : evalIRTerm b.term st = .jump r.bid #[] := by
      rw [test]
      simp [branch, evalIRTerm, CmpOp.evalU64, immediate, hit]
    refine ⟨_, .jump rfl found jump invoke rfl (.stop _), .inr ?_⟩
    exact ⟨len, rfl, mem, env, input, r, members _ (.head _), hit.symm.trans op, rfl, rfl, helper⟩
  have miss : evalIRTerm b.term st = .jump (missTarget rs) (missArgs rs) := by
    rw [test]
    simp [branch, evalIRTerm, CmpOp.evalU64, immediate, hit]
  have remaining : ∀ a ∈ routes, a.opcode = loadBytes x.initMem l.ixBase .b1 → a ∈ rs := by
    intro a ha same
    rcases List.mem_cons.mp (cover a ha same) with eq | laterMatch
    · subst a
      exact absurd (op.trans same.symm) hit
    exact laterMatch
  cases rs with
  | nil =>
    have unknown : ∀ a ∈ routes, a.opcode ≠ loadBytes x.initMem l.ixBase .b1 := by
      intro a ha same
      cases remaining a ha same
    refine ⟨_, .jump rfl found miss empty rfl (.stop _),
      .inl ⟨.inr unknown, rfl, _, empty, ?_, mem, env⟩⟩
    change IRTermResult.ret (st.vregs 8) = _
    rw [err]
  | cons q qs =>
    simp only [checkLater, Bool.and_eq_true] at later
    obtain ⟨⟨nextBlock, nextHandler⟩, more⟩ := later
    have next := of_decide_eq_true nextBlock
    obtain ⟨out, steps, result⟩ := follow q qs (laterTest q qs) empty next rfl nextHandler more
      (fun a ha => members a (.tail _ ha)) remaining st host len mem env input err op
    exact ⟨out, .jump rfl found miss next rfl steps, result⟩
termination_by rs.length

/-- Follow each comparison in the emitted order. An empty instruction has
    already returned. A miss at the last comparison returns the same error. -/
theorem routeSound (walk : checkWalk p = true) (ok : checkRoutes p = true)
    (parsed : Parsed p l x c) : ∃ out, Checked p l c out ∧ Routed p l x out := by
  rcases parsed with ⟨empty, ret⟩ | ⟨len, func, bid, stmts, mem, host, input, err, _, _, op⟩
  · exact ⟨c, .stop _, .inl ⟨.inl empty, ret⟩⟩
  obtain ⟨_, _, code⟩ := checkedShape walk
  obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp ok
  have eq : c = testing p opcodeBlock c.st c.env := by
    calc
      c = ⟨c.func, c.bid, c.stmts, c.st, c.env⟩ := rfl
      _ = testing p opcodeBlock c.st c.env := by rw [func, bid, stmts]; rfl
  obtain ⟨out, steps, result⟩ := follow initialRoute laterRoutes opcodeBlock code.empty
    code.opcode rfl first later (fun _ h => h) (fun _ h _ => h) c.st c.env len mem host input err op
  exact ⟨out, eq.symm ▸ steps, result⟩

end Percolator.Futarchy.Optimized
