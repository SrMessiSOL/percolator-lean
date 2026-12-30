import LeanSVM.Compiler.DataLenBoundsMem

/-!
A proof-relevant read check for a prefix of the optimized program. The transition
rules use the actual compiler semantics, including the call's entry register
binding, frame and return. There is no rule for skipping a helper body.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.Optimized
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds

/-- A memory-checked run up to a continuation, including nested callees.
    These rules cover plain statements, jumps and both helper return forms.
    Any other instruction must be left to a separate proof. -/
inductive Checked (p : Program) (l : DataLenLayout) : IRCursor → IRCursor → Prop
  | stop (c : IRCursor) : Checked p l c c
  | plain {c : IRCursor} {s : Stmt} {rest : List Stmt} {st : IRState} {endAt : IRCursor} :
      c.stmts = s :: rest → isPlainStmt s = true → evalIRStmt s c.st = some st →
      StmtAccessInBounds (l.liveRegions c.st.mem) c.st s →
      Checked p l { c with stmts := rest, st := st } endAt → Checked p l c endAt
  | jump {c : IRCursor} {b t : Block} {id : BlockId} {args : Array VReg} {endAt : IRCursor} :
      c.stmts = [] → findBlock? c.func.blocks.toList c.bid = some b →
      evalIRTerm b.term c.st = .jump id args → findBlock? c.func.blocks.toList id = some t →
      (args.size == t.params.size) = true →
      Checked p l { c with bid := id, stmts := t.stmts.toList, st := bindBlockParams t.params args c.st }
        endAt → Checked p l c endAt
  | call {c : IRCursor} {dst : Option VReg} {lbl : String} {args : Array VReg}
      {rest : List Stmt} {f : Func} {b : Block} {ret : IRCursor} {rv : UInt64}
      {mem : UInt64 → UInt8} {env : SvmMeta} {endAt : IRCursor} :
      c.stmts = .call dst lbl args :: rest →
      findHelper? p.helpers.toList lbl = some f → (args.size == f.params.size) = true →
      findBlock? f.blocks.toList 0 = some b →
      Checked p l
        { func := f, bid := 0, stmts := b.stmts.toList
          st := initFuncIRState f (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
            c.st.rodataBase c.st.rodataBytes
          env := c.env } ret →
      ret.Ret rv mem env →
      Checked p l { c with stmts := rest, st := hostResult c.st dst rv mem, env := env } endAt →
      Checked p l c endAt
  | callTagWord {c : IRCursor} {t w : VReg} {lbl : String} {args : Array VReg}
      {rest : List Stmt} {f : Func} {b : Block} {ret : IRCursor} {tag word : UInt64}
      {mem : UInt64 → UInt8} {env : SvmMeta} {endAt : IRCursor} :
      c.stmts = .callTagWord t w lbl args :: rest →
      findHelper? p.helpers.toList lbl = some f → (args.size == f.params.size) = true →
      findBlock? f.blocks.toList 0 = some b →
      Checked p l
        { func := f, bid := 0, stmts := b.stmts.toList
          st := initFuncIRState f (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
            c.st.rodataBase c.st.rodataBytes
          env := c.env } ret →
      ret.RetTagWord tag word mem env →
      Checked p l { c with stmts := rest, st := ((c.st.setMem mem).setVReg t tag).setVReg w word,
                           env := env } endAt →
      Checked p l c endAt

variable {p : Program} {l : DataLenLayout} {a b c : IRCursor}

/-- Forgetting the checks leaves a genuine execution in lean-svm's IR. -/
theorem Checked.run (h : Checked p l a b) : IRSegs p a b := by
  induction h with
  | stop => exact .refl _
  | plain hs hp he _ _ ih => exact .step (.plain hs hp he) ih
  | jump h0 hf ht hb ha _ ih => exact .step (.jump h0 hf ht hb ha) ih
  | call hs hf ha hb _ hr _ sub tail => exact .step (.call hs hf ha hb sub hr) tail
  | callTagWord hs hf ha hb _ hr _ sub tail => exact .step (.callTagWord hs hf ha hb sub hr) tail

theorem Checked.trans (h : Checked p l a b) (k : Checked p l b c) : Checked p l a c := by
  induction h with
  | stop => exact k
  | plain hs hp he safe _ ih => exact .plain hs hp he safe (ih k)
  | jump h0 hf ht hb ha _ ih => exact .jump h0 hf ht hb ha (ih k)
  | call hs hf ha hb sub hr _ _ tail => exact .call hs hf ha hb sub hr (tail k)
  | callTagWord hs hf ha hb sub hr _ _ tail => exact .callTagWord hs hf ha hb sub hr (tail k)

end Percolator.Futarchy.Optimized
