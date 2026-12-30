import Percolator.Verify.FutarchyFrontIR

/-!
# Returning from an optimized handler

All dispatcher continuations are register-only. The callee can even replace
the entire memory and host state. Nothing about the old account lengths is
required or reintroduced. Joining a call requires the real callee execution.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 1400000

private def successBlock : Block := ⟨63, #[], #[.constImm 76 0], .ret 76⟩

private def testError (r : Route) : Block :=
  ⟨r.err, #[], #[], .brCmpImm .ne r.word 0 (r.err + 1) #[] (r.err + 2) #[]⟩

private def keepError (r : Route) : Block :=
  ⟨r.err + 1, #[], #[], .jmp (r.err + 3) #[r.word]⟩

private def zeroError (r : Route) : Block :=
  ⟨r.err + 2, #[], #[.constImm (r.word + 3) 4294967296], .jmp (r.err + 3) #[r.word + 3]⟩

private def finishError (r : Route) : Block :=
  ⟨r.err + 3, #[r.word + 2], #[], .ret (r.word + 2)⟩

def checkReturns (p : Program) : Bool :=
  decide (hasBlock p.entry successBlock) &&
    routes.all fun r => decide (r.tag ≠ r.word ∧ hasBlock p.entry r.invoke ∧
      hasBlock p.entry (testError r) ∧ hasBlock p.entry (keepError r) ∧
      hasBlock p.entry (zeroError r) ∧ hasBlock p.entry (finishError r))

def dispatchResult (tag word : UInt64) : UInt64 :=
  if tag = 0 then 0 else if word = 0 then 4294967296 else word

/-- The exact resume cursor of IRStep.callTagWord in a routed block. -/
def resumeDispatch (p : Program) (r : Route) (st : IRState) (tag word : UInt64)
    (mem : UInt64 → UInt8) (host : SvmMeta) : IRCursor :=
  ⟨p.entry, r.bid, [], ((st.setMem mem).setVReg r.tag tag).setVReg r.word word, host⟩

variable {p : Program} {l : DataLenLayout} {r : Route}

/-- No dependency on pre-call memory or on tag/word validity. The custom
    error zero is mapped to the runtime's nonzero encoding. -/
theorem returnSound (ok : checkReturns p = true) (member : r ∈ routes)
    (st : IRState) (tag word : UInt64) (mem : UInt64 → UInt8) (host : SvmMeta) :
    ∃ out, Checked p l (resumeDispatch p r st tag word mem host) out ∧
      out.Ret (dispatchResult tag word) mem host := by
  obtain ⟨good, all⟩ := Bool.and_eq_true_iff.mp ok
  have success := of_decide_eq_true good
  obtain ⟨ne, invoke, test, keep, zero, finish⟩ :=
    of_decide_eq_true (List.all_eq_true.mp all r member)
  let s := ((st.setMem mem).setVReg r.tag tag).setVReg r.word word
  have hTag : s.vregs r.tag = tag := by
    unfold s
    rw [IRState.setVReg_ne _ _ _ _ ne, IRState.setVReg_same]
  have hWord : s.vregs r.word = word := IRState.setVReg_same ..
  by_cases ht : tag = 0
  · rw [dispatchResult, ite_eq_left ht]
    refine ⟨_, .jump (args := #[]) (id := 63) rfl invoke ?_ success rfl
      (.plain rfl rfl rfl trivial (.stop _)), ⟨rfl, _, success, rfl, rfl, rfl⟩⟩
    change (if CmpOp.eq.evalU64 (s.vregs r.tag) 0 then IRTermResult.jump 63 #[]
      else IRTermResult.jump r.err #[]) = _
    rw [hTag, ht]
    rfl
  have fail : evalIRTerm r.invoke.term s = .jump r.err #[] := by
    change (if CmpOp.eq.evalU64 (s.vregs r.tag) 0 then IRTermResult.jump 63 #[]
      else IRTermResult.jump r.err #[]) = _
    simp [CmpOp.evalU64, hTag, ht]
  rw [dispatchResult, ite_eq_right ht]
  by_cases hw : word = 0
  · rw [ite_eq_left hw]
    refine ⟨_, .jump rfl invoke fail test rfl
      (.jump (args := #[]) (id := r.err + 2) rfl test ?_ zero rfl
        (.plain rfl rfl rfl trivial (.jump rfl zero rfl finish rfl (.stop _)))),
      ⟨rfl, _, finish, ?_, rfl, rfl⟩⟩
    · change (if CmpOp.ne.evalU64 (s.vregs r.word) 0 then IRTermResult.jump (r.err + 1) #[]
        else IRTermResult.jump (r.err + 2) #[]) = _
      rw [hWord, hw]
      rfl
    · let z := s.setVReg (r.word + 3) 4294967296
      change IRTermResult.ret ((z.setVReg (r.word + 2) (z.vregs (r.word + 3))).vregs
        (r.word + 2)) = IRTermResult.ret 4294967296
      rw [IRState.setVReg_same]
      exact congrArg IRTermResult.ret (IRState.setVReg_same ..)
  · rw [ite_eq_right hw]
    refine ⟨_, .jump rfl invoke fail test rfl
      (.jump (args := #[]) (id := r.err + 1) rfl test ?_ keep rfl
        (.jump rfl keep rfl finish rfl (.stop _))), ⟨rfl, _, finish, ?_, rfl, rfl⟩⟩
    · change (if CmpOp.ne.evalU64 (s.vregs r.word) 0 then IRTermResult.jump (r.err + 1) #[]
        else IRTermResult.jump (r.err + 2) #[]) = _
      simp [CmpOp.evalU64, hWord, hw]
    · change IRTermResult.ret ((s.setVReg (r.word + 2) (s.vregs r.word)).vregs
        (r.word + 2)) = IRTermResult.ret word
      rw [IRState.setVReg_same, hWord]

/-- The continuation can only be joined to a real nested execution with
    the actual argument, frame pointer, return words and effects. -/
theorem joinReturn {c ce : IRCursor} {f : Func} {b : Block} {tag word : UInt64}
    {mem : UInt64 → UInt8} {host : SvmMeta}
    (ok : checkReturns p = true) (member : r ∈ routes)
    (fn : c.func = p.entry) (bid : c.bid = r.bid)
    (stmts : c.stmts = [.callTagWord r.tag r.word r.label #[0]])
    (lookup : findHelper? p.helpers.toList r.label = some f) (params : f.params = #[0])
    (start : findBlock? f.blocks.toList 0 = some b) (first : b.id = 0)
    (body : Checked p l (enter f b (callState f c) c.env) ce) (ret : ce.RetTagWord tag word mem host) :
    ∃ out, Checked p l c out ∧
      Checked p l (resumeDispatch p r c.st tag word mem host) out ∧
      out.Ret (dispatchResult tag word) mem host := by
  obtain ⟨out, checked, done⟩ := returnSound (l := l) ok member c.st tag word mem host
  have tail := checked
  unfold resumeDispatch at tail
  rw [← fn, ← bid] at tail
  unfold enter at body
  rw [first] at body
  exact ⟨out, .callTagWord stmts lookup (by rw [params]; rfl) start body ret tail, checked, done⟩

/-- Complete checked execution of an empty, unsupported or wrong-count
    instruction. Matching a known handler's count is excluded. -/
theorem countErrorReturns (front : checkFront p = true) (returns : checkReturns p = true)
    (x : Input) (base : x.ptr = l.inputBase) (headers : l.InitHeadersIntact x.initMem)
    (words : l.IxHeadersIntact x.initMem)
    (bad : ∀ a ∈ routes, 0 < l.ixLen → a.opcode = loadBytes x.initMem l.ixBase .b1 →
      (signExt32 (Arity.count a.opcode)).toNat ≠ l.slots.length) :
    ∃ out code, Checked p l (initCursor p x headBlock) out ∧
      out.Ret code x.initMem x.hostState ∧
      (code = 12884901888 ∨ code = 47244640256 ∨ code = 8589934592) := by
  obtain ⟨_, c, path, result⟩ := frontSound front x base headers words
  rcases result with ⟨_, ret⟩ |
      ⟨len, fn, mem, host, _, a, member, op, bid, stmts, f, pat, ce, lookup, params, start, body, guard⟩
  · exact ⟨c, _, path, ret, .inl rfl⟩
  have same : (callState f c).mem = x.initMem := by simp [callState, initFuncIRState, mem]
  rcases guard with ⟨_, ret⟩ | ⟨_, ret⟩ | ⟨eq, _⟩
  · obtain ⟨out, run, _, done⟩ := joinReturn returns member fn bid stmts lookup params
      (b := Arity.minBlock pat (Arity.count a.opcode)) start rfl body ret
    rw [same, host] at done
    exact ⟨out, 47244640256, path.trans run, done, .inr (.inl rfl)⟩
  · obtain ⟨out, run, _, done⟩ := joinReturn returns member fn bid stmts lookup params
      (b := Arity.minBlock pat (Arity.count a.opcode)) start rfl body ret
    rw [same, host] at done
    exact ⟨out, 8589934592, path.trans run, done, .inr (.inr rfl)⟩
  · exact absurd eq (bad a member len op)

end Percolator.Futarchy.Optimized
