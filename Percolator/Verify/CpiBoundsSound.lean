/-
  SPDX-License-Identifier: Apache-2.0
  Adapted from aeyakovenko/lean-svm, LeanSVM/Compiler/DataLenBounds
  (VC, Infer and Sound), revision 8393f43f591e5caf7a0b4e68725d0d231bc7bc44.
  This fork adds a separate check and proof for effectful helper calls.
  The pinned compiler, input representation and IR semantics are unchanged.
-/
import Percolator.Verify.CpiBounds
import LeanSVM.Compiler.DataLenBoundsSound

/-!
# Soundness for calls which can change account lengths

All nested cursors use the same CPI host bound. Each call must reach a
verified helper under a strictly smaller rank. On return only the live bounds
from the final state of the callee are required. We do not assume that the
pre-call lengths are preserved, even by a helper with no direct CPI site.

The result concerns the pinned `StmtAccessInBounds` for reachable IR cursors.
It gives no credit for unmodelled syscalls or unverified pointer origins.
-/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds
open LeanSVM.Compiler.DataLenBounds
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

set_option maxHeartbeats 1600000

/-- Inductive execution invariant carried across `IRStep`, `IRSegs`, and `IRReachWithCalls`. -/
def Invariant (cert : DataLenBoundsCert) (layout : DataLenLayout) (prog : Program)
    (h0 : SvmMeta) (fcert : FuncDataLenCert) (c : IRCursor) : Prop :=
  flow prog cert c.func fcert = true ∧
  c.env.cpiHandler = h0.cpiHandler ∧
  ∃ (blk : Block) (env envEnd : DataLenEnv),
    findBlock? c.func.blocks.toList c.bid = some blk ∧
    (∀ st ∈ c.stmts, st ∈ blk.stmts.toList) ∧
    transferList cert.minSlots fcert.rank prog.helpers.toList cert.helpers c.stmts env =
      some envEnd ∧
    TermEdgesOk c.func.blocks.toList fcert envEnd blk.term ∧
    DataLenEnvHolds layout env c.st ∧
    c.st.rodataBase = layout.rodataBase ∧
    65536 ≤ c.st.stackPtr.toNat ∧
    c.st.stackPtr.toNat + 4096 * fcert.rank + 66560 ≤ ACC_MEM_LO.toNat

private theorem findBlock?_mem {blocks : List Block} {bid : BlockId} {blk : Block}
    (h : findBlock? blocks bid = some blk) : blk ∈ blocks ∧ blk.id = bid :=
  ⟨List.mem_of_find?_eq_some h, eq_of_beq (by simpa using List.find?_some h)⟩

theorem termSound {blocks : List Block} {fc : FuncDataLenCert} {e : DataLenEnv} {t : Term}
    (ok : verifyTerm blocks fc e t = true) : TermEdgesOk blocks fc e t := by
  cases t with
  | jmp _ _ | ret _ => exact ok
  | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ =>
    simp only [verifyTerm, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    exact ⟨fun hf => ok.1.resolve_left fun hc => Bool.noConfusion (hc.symm.trans hf),
      fun hf => ok.2.resolve_left fun hc => Bool.noConfusion (hc.symm.trans hf)⟩
  | retTagWord _ _ | unreach => trivial

private theorem cursorInv_of_block_entry {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {fcert : FuncDataLenCert}
    {c : IRCursor} {blk : Block} {env0 : DataLenEnv}
    (hFuncOk : flow prog cert c.func fcert = true)
    (hHnd : c.env.cpiHandler = h0.cpiHandler)
    (hBlk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hStmtsEq : c.stmts = blk.stmts.toList)
    (hLookup : assocGet fcert.blocks c.bid = some env0)
    (hEnv : DataLenEnvHolds layout env0 c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * fcert.rank + 66560 ≤ ACC_MEM_LO.toNat) :
    Invariant cert layout prog h0 fcert c := by
  have ⟨hMem, hId⟩ := findBlock?_mem hBlk
  have hFuncOrig := hFuncOk
  have hBlkOk := List.all_eq_true.mp hFuncOk blk hMem
  unfold verifyBlock at hBlkOk
  rw [hId, hLookup] at hBlkOk
  simp only [Bool.and_eq_true] at hBlkOk
  cases hStep : transferList cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      blk.stmts.toList env0 with
  | none =>
    rw [hStep] at hBlkOk
    cases hBlkOk.2
  | some envEnd =>
    rw [hStep] at hBlkOk
    refine ⟨hFuncOrig, hHnd, blk, env0, envEnd, hBlk,
      fun st hst => hStmtsEq ▸ hst, hStmtsEq ▸ hStep, ?_, hEnv, hRo, hStkLo, hStkHi⟩
    exact termSound hBlkOk.2

private theorem transfer_plain (slots rank : Nat) (helpers : List Func) (contracts : HelperCerts)
    (env : DataLenEnv) (s : Stmt) (plain : isPlainStmt s = true) :
    transfer slots rank helpers contracts env s =
      checkAndStepStmt slots rank helpers contracts env s := by
  unfold transfer
  have same : afterStep env s = id := by cases s <;> first | rfl | cases plain
  rw [same, Option.map_id]
  rfl

private theorem transfer_syscall (slots rank : Nat) (helpers : List Func) (contracts : HelperCerts)
    (env : DataLenEnv) (d : Option VReg) (sym : String) (args : Array VReg) :
    transfer slots rank helpers contracts env (.syscall d sym args) =
      checkAndStepStmtCore slots rank helpers contracts env (.syscall d sym args) := by
  unfold transfer checkAndStepStmt
  rw [show afterStep env (.syscall d sym args) = id from rfl, Option.map_id]
  exact (congrArg (Option.map · _) (funext fun _ => rfl)).trans (congrFun Option.map_id _)

private theorem callee_entry_of_contract {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {curRank : Nat} {c : IRCursor} {env : DataLenEnv}
    {lbl : String} {args : Array VReg} {hf : Func} {blk0 : Block} {q : String × FuncDataLenCert}
    (hProg : checkHelpers cert prog = true)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0)
    (hHc : cert.helpers.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) = some q)
    (hHnd : c.env.cpiHandler = h0.cpiHandler)
    (hEnv : DataLenEnvHolds layout env c.st)
    (hRo : c.st.rodataBase = layout.rodataBase)
    (hStkLo : 65536 ≤ c.st.stackPtr.toNat)
    (hStkHi : c.st.stackPtr.toNat + 4096 * curRank + 66560 ≤ ACC_MEM_LO.toNat) :
    Invariant cert layout prog h0 q.2
      { func := hf, bid := 0, stmts := blk0.stmts.toList
        st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
          (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
        env := c.env } := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hFindEq : prog.helpers.toList.find? (fun h => h.labelPrefix == lbl) = some hf := hHelper
  have hMem := List.mem_of_find?_eq_some hHc
  have hPred := List.find?_some hHc
  simp only [callAccepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPred
  obtain ⟨hLbl, ⟨⟨⟨⟨hRankLt, hPreOk⟩, hArgsSz⟩, hPkSz⟩, hArgsOk⟩, hMinOk⟩ := hPred
  have hfAll := List.all_eq_true.mp hProg q hMem
  rw [hLbl, hFindEq] at hfAll
  obtain ⟨lbl', hc⟩ := q
  dsimp only at hRankLt hPreOk hArgsSz hPkSz hArgsOk hMinOk hfAll
  have hcFuncOk' := hfAll
  simp only [verifyFunc, Bool.and_eq_true] at hcFuncOk'
  rcases hcFuncOk' with ⟨⟨⟨_, hNoDupP⟩, hBlk0Chk⟩, checkedFlow⟩
  rw [show findBlockById? hf.blocks.toList 0 = some blk0 from hBlk0] at hBlk0Chk
  cases hEnv0 : assocGet hc.blocks 0 with
  | none => simp [hEnv0] at hBlk0Chk
  | some env0 =>
    rw [hEnv0] at hBlk0Chk
    simp only [Bool.and_eq_true] at hBlk0Chk
    have hPreCpiH : hc.paramPreCpi = true → layout.InitHeadersIntact c.st.mem := by
      intro hPc
      simp only [hPc, Bool.not_true, Bool.false_or] at hPreOk
      exact hEnv.hPreCpi hPreOk
    have hInitEnv : DataLenEnvHolds layout
        (DataLenEnv.ofParams hf.params hc.paramKinds hc.paramMinLens hc.paramPreCpi)
        (initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
          c.st.rodataBase c.st.rodataBytes) := by
      have hIxH : hc.paramPreCpi = true → layout.IxHeadersIntact c.st.mem := by
        intro hPc
        simp only [hPc, Bool.not_true, Bool.false_or] at hPreOk
        exact hEnv.hIxPre hPreOk
      refine ofParams_sound (by simp [hArgsSz]) hPkSz hNoDupP hEnv.hLive hPreCpiH hIxH ?_ ?_
      · intro i hi
        have hAll := List.all_eq_true.mp hArgsOk i (List.mem_range.mpr (by omega))
        have hLe := ptrKindLe_sound hAll (hEnv.hRegs args[i]!)
        have hiA : i < args.size := by omega
        have hiK : i < hc.paramKinds.size := by omega
        simpa [hiA, hiK] using hLe
      · intro p hp s hs
        have hm := of_decide_eq_true (List.all_eq_true.mp hMinOk p hp)
        exact Nat.le_trans hm (hEnv.hMinLen p.1 s hs)
    have hSpPlus : (c.st.stackPtr + 4096).toNat = c.st.stackPtr.toNat + 4096 := by
      rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    exact cursorInv_of_block_entry checkedFlow hHnd
      hBlk0 rfl hEnv0 (dataLenEnv_le_sound hBlk0Chk.2 hInitEnv)
      (by simp [initFuncIRState, hRo])
      (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
          omega)
      (by simp only [initFuncIRState, bindParallelVals_stackPtr, hSpPlus]
          have hMul : 4096 * hc.rank + 4096 ≤ 4096 * curRank := by omega
          omega)

private theorem contract_of_call {numSlots curRank : Nat} {helpers : List Func}
    {helperCerts : HelperCerts} {env env1 : DataLenEnv} {dst? : Option VReg}
    {lbl : String} {args : Array VReg} {hf : Func} (hHelper : findHelper? helpers lbl = some hf)
    (hOne : transfer numSlots curRank helpers helperCerts env (.call dst? lbl args) = some env1) :
    ∃ q, helperCerts.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) = some q ∧
      result env.scrubDataLen dst? = env1 := by
  obtain ⟨_, raw, eq⟩ := Option.map_eq_some_iff.mp hOne
  obtain ⟨_, core, _⟩ := Option.map_eq_some_iff.mp raw
  simp only [checkAndStepStmtCore] at core
  rw [show helpers.find? (fun h => h.labelPrefix == lbl) = some hf from hHelper] at core
  dsimp only at core
  cases found : helperCerts.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) with
  | none => simp [found] at core
  | some q => exact ⟨q, rfl, eq⟩

private theorem contract_of_callTagWord {numSlots curRank : Nat} {helpers : List Func}
    {helperCerts : HelperCerts} {env env1 : DataLenEnv} {t w : VReg}
    {lbl : String} {args : Array VReg} {hf : Func} (hHelper : findHelper? helpers lbl = some hf)
    (hOne : transfer numSlots curRank helpers helperCerts env (.callTagWord t w lbl args) = some env1) :
    ∃ q, helperCerts.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) = some q ∧
      (env.scrubDataLen.setReg t .unknown).setReg w .unknown = env1 := by
  obtain ⟨_, raw, eq⟩ := Option.map_eq_some_iff.mp hOne
  obtain ⟨_, core, _⟩ := Option.map_eq_some_iff.mp raw
  simp only [checkAndStepStmtCore] at core
  rw [show helpers.find? (fun h => h.labelPrefix == lbl) = some hf from hHelper] at core
  dsimp only at core
  cases found : helperCerts.find? (fun p => p.1 == lbl && callAccepts curRank env hf args p.2) with
  | none => simp [found] at core
  | some q => exact ⟨q, rfl, eq⟩

/-- `callee_entry_of_contract` at a cursor satisfying `Invariant`, for `IRReachWithCalls`. -/
private theorem callee_entry_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {fcert : FuncDataLenCert} {c : IRCursor}
    {dst? : Option VReg} {lbl : String} {args : Array VReg} {rest : List Stmt}
    {hf : Func} {blk0 : Block}
    (hProg : checkHelpers cert prog = true)
    (hInv : Invariant cert layout prog h0 fcert c)
    (hStmtsEq : c.stmts = .call dst? lbl args :: rest)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0) :
    ∃ (hc : FuncDataLenCert),
      Invariant cert layout prog h0 hc
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
          env := c.env } := by
  rcases hInv with ⟨_, hHnd, _, env, _, _, _, hStmts, _, hEnv, hRo, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [transferList] at hStmts
  cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env (.call dst? lbl args) with
  | none => simp [hOne] at hStmts
  | some env1 =>
    obtain ⟨q, hq, _⟩ := contract_of_call hHelper hOne
    exact ⟨q.2, callee_entry_of_contract hProg hHelper hBlk0 hq hHnd hEnv hRo hStkLo hStkHi⟩

private theorem callee_entry_cursorInv_tagWord {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {fcert : FuncDataLenCert} {c : IRCursor}
    {t w : VReg} {lbl : String} {args : Array VReg} {rest : List Stmt} {hf : Func} {blk0 : Block}
    (hProg : checkHelpers cert prog = true)
    (hInv : Invariant cert layout prog h0 fcert c)
    (hStmtsEq : c.stmts = .callTagWord t w lbl args :: rest)
    (hHelper : findHelper? prog.helpers.toList lbl = some hf)
    (hBlk0 : findBlock? hf.blocks.toList 0 = some blk0) :
    ∃ (hc : FuncDataLenCert),
      Invariant cert layout prog h0 hc
        { func := hf, bid := 0, stmts := blk0.stmts.toList
          st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem
            (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
          env := c.env } := by
  rcases hInv with ⟨_, hHnd, _, env, _, _, _, hStmts, _, hEnv, hRo, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [transferList] at hStmts
  cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env (.callTagWord t w lbl args) with
  | none => simp [hOne] at hStmts
  | some env1 =>
    obtain ⟨q, hq, _⟩ := contract_of_callTagWord hHelper hOne
    exact ⟨q.2, callee_entry_of_contract hProg hHelper hBlk0 hq hHnd hEnv hRo hStkLo hStkHi⟩

private theorem hostResult_envHolds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {dst? : Option VReg} {rv : UInt64} {mem' : UInt64 → UInt8}
    (hBase : DataLenEnvHolds layout env { st with mem := mem' }) :
    DataLenEnvHolds layout (result env dst?) (hostResult st dst? rv mem') := by
  unfold hostResult result
  cases dst? with
  | none => exact hBase
  | some d => exact dataLenEnv_setReg_sound hBase trivial

/-- The nested execution in either kind of call is part of the induction.
    We must recover live bounds from that execution before restoring the caller. -/
theorem segment {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta}
    (hProg : checkHelpers cert prog = true) (hMin : cert.minSlots ≤ layout.slots.length)
    (host : CpiHostBounded layout h0)
    {a b : IRCursor} (path : IRSegs prog a b) :
    ∀ {fcert : FuncDataLenCert}, Invariant cert layout prog h0 fcert a →
      Invariant cert layout prog h0 fcert b := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine @IRSegs.rec prog
    (motive_1 := fun a b _ => ∀ {fcert}, Invariant cert layout prog h0 fcert a →
        Invariant cert layout prog h0 fcert b)
    (motive_2 := fun a b _ => ∀ {fcert}, Invariant cert layout prog h0 fcert a →
        Invariant cert layout prog h0 fcert b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b path
  · intro c s rest st1 hStmtsEq plain hEval fcert hInv
    rcases hInv with ⟨hFuncOk, hHnd, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [transferList] at hStmts
    cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env s with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      rw [transfer_plain _ _ _ _ _ _ plain] at hOne
      have ⟨_, hEnv1, hSp1, hRo1, _⟩ := step_preserves_env hMin hEnv hRo hStkLo
        (by omega) hOne hEval
      exact ⟨hFuncOk, hHnd, blk, env1, envEnd, hBlk,
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem s hst),
        hStmts, hTerm, hEnv1, hRo1 ▸ hRo, hSp1 ▸ hStkLo, hSp1 ▸ hStkHi⟩
  · intro c dst? sym args rest rv mem' env' hStmtsEq hCall fcert hInv
    rcases hInv with ⟨hFuncOk, hHnd, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [transferList] at hStmts
    cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.syscall dst? sym args) with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      rw [transfer_syscall] at hOne
      simp only [checkAndStepStmtCore] at hOne
      have hSp : (hostResult c.st dst? rv mem').stackPtr = c.st.stackPtr := by
        cases dst?
        all_goals rfl
      have hRo' : (hostResult c.st dst? rv mem').rodataBase = c.st.rodataBase := by
        cases dst?
        all_goals rfl
      have hSub' : ∀ st ∈ rest, st ∈ blk.stmts.toList :=
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem _ hst)
      have mkNonCpi : layout.HeadersAgree c.st.mem mem' ∧ env'.cpiHandler = c.env.cpiHandler →
          result env dst? = env1 →
          Invariant cert layout prog h0 fcert
            { c with stmts := rest, st := hostResult c.st dst? rv mem', env := env' } := by
        intro ⟨hHa, hHnd'⟩ hEq1
        rw [← hEq1] at hStmts
        exact ⟨hFuncOk, hHnd'.trans hHnd, blk, _, envEnd, hBlk, hSub',
          hStmts, hTerm, hostResult_envHolds (dataLenEnv_setMem_of_headersAgree hEnv hHa),
          hRo' ▸ hRo, hSp ▸ hStkLo, hSp ▸ hStkHi⟩
      split at hOne
      · rename_i hPure
        exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall (Or.inl hPure))
          (Option.some.inj hOne)
      · split at hOne
        · rename_i hMemR
          split at hOne
          · split at hOne
            · split at hOne
              · exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall (Or.inr (Or.inl hMemR)))
                  (Option.some.inj hOne)
              · cases hOne
            · cases hOne
          · cases hOne
        · split at hOne
          · rename_i hStkSym
            split at hOne
            · rename_i h0Arg
              split at hOne
              · rename_i hStkReg
                exact mkNonCpi (syscall_non_cpi_preserves hEnv hCall
                  (Or.inr (Or.inr ⟨hStkSym, h0Arg, eq_of_beq hStkReg⟩))) (Option.some.inj hOne)
              · cases hOne
            · cases hOne
          · split at hOne
            · rename_i hCpiSym
              have hEq1 : result env.scrubDataLen dst? = env1 := Option.some.inj hOne
              have hSymEq : sym = "sol_invoke_signed_c" := eq_of_beq hCpiSym
              subst hSymEq
              have live := host (evalCallArgs c.st args) c.st.mem c.env rv mem' env'
                hHnd hCall hEnv.hLive
              have handler := (syscall_cpi_preserves_handler hCall).trans hHnd
              rw [← hEq1] at hStmts
              exact ⟨hFuncOk, handler, blk, _, envEnd, hBlk, hSub', hStmts, hTerm,
                hostResult_envHolds (scrubDataLen_holds hEnv live),
                hRo' ▸ hRo, hSp ▸ hStkLo, hSp ▸ hStkHi⟩
            · cases hOne
  · intro c dst? lbl args rest hf blk0 ce rv mem' env' hStmtsEq hHelper _ hBlk0
      _ hRet ihSegs fcert hInv
    rcases hInv with ⟨hFuncOk, hHnd, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [transferList] at hStmts
    cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.call dst? lbl args) with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      obtain ⟨_, hq, hEnv1Eq⟩ := contract_of_call hHelper hOne
      have hCalleeInv0 := callee_entry_of_contract hProg hHelper hBlk0 hq hHnd hEnv hRo hStkLo hStkHi
      rw [← hEnv1Eq] at hStmts
      obtain ⟨_, hCeHnd, _, _, _, _, _, _, _, calleeEnv, _⟩ := ihSegs hCalleeInv0
      obtain ⟨_, _, _, _, hMemE, hEnvE⟩ := hRet
      have live : layout.LiveBoundsIntact mem' := hMemE ▸ calleeEnv.hLive
      have hBase := scrubDataLen_holds hEnv live
      have hSub' : ∀ st ∈ rest, st ∈ blk.stmts.toList :=
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem _ hst)
      have sp : (hostResult c.st dst? rv mem').stackPtr = c.st.stackPtr := by
        cases dst? <;> rfl
      have ro : (hostResult c.st dst? rv mem').rodataBase = c.st.rodataBase := by
        cases dst? <;> rfl
      exact ⟨hFuncOk, hEnvE ▸ hCeHnd, blk, _, envEnd, hBlk, hSub', hStmts, hTerm,
        hostResult_envHolds hBase, ro ▸ hRo, sp ▸ hStkLo, sp ▸ hStkHi⟩
  · intro c t w lbl args rest hf blk0 ce a' b' mem' env' hStmtsEq hHelper _ hBlk0 _ hRet ihSegs fcert hInv
    rcases hInv with ⟨hFuncOk, hHnd, blk, env, envEnd, hBlk, hSub, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    rw [hStmtsEq] at hStmts
    simp only [transferList] at hStmts
    cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
        env (.callTagWord t w lbl args) with
    | none => simp [hOne] at hStmts
    | some env1 =>
      rw [hOne] at hStmts
      obtain ⟨q, hq, hEnv1Eq⟩ := contract_of_callTagWord hHelper hOne
      have hCalleeInv0 := callee_entry_of_contract hProg hHelper hBlk0 hq hHnd hEnv hRo hStkLo hStkHi
      rw [← hEnv1Eq] at hStmts
      obtain ⟨_, hCeHnd, _, _, _, _, _, _, _, calleeEnv, _⟩ := ihSegs hCalleeInv0
      obtain ⟨_, _, _, _, hMemE, hEnvE⟩ := hRet
      have live : layout.LiveBoundsIntact mem' := hMemE ▸ calleeEnv.hLive
      have hBase := scrubDataLen_holds hEnv live
      have hSub' : ∀ st ∈ rest, st ∈ blk.stmts.toList :=
        fun st hst => hSub st (hStmtsEq ▸ List.mem_cons_of_mem _ hst)
      exact ⟨hFuncOk, hEnvE ▸ hCeHnd, blk, _, envEnd, hBlk, hSub', hStmts, hTerm,
        dataLenEnv_setReg_sound (dataLenEnv_setReg_sound hBase trivial) trivial,
        hRo, hStkLo, hStkHi⟩
  · intro c blkJ tb tgt args hStmtsEq hBlkJ hEval hTb _ fcert hInv
    rcases hInv with ⟨hFuncOk, hHnd, blk, env, envEnd, hBlk, _, hStmts, hTerm,
      hEnv, hRo, hStkLo, hStkHi⟩
    have hBlkEq : blkJ = blk := Option.some.inj (hBlkJ.symm.trans hBlk)
    subst hBlkEq
    rw [hStmtsEq] at hStmts
    have hEndEq : env = envEnd := Option.some.inj hStmts
    obtain ⟨bEnv, hEdge, hBEnv⟩ := refineTerm_jump hEnv (hEndEq ▸ hTerm) hEval
    unfold checkEdge at hEdge
    rw [show findBlockById? c.func.blocks.toList tgt = some tb from hTb] at hEdge
    cases hDst : assocGet fcert.blocks tgt with
    | none => simp [hDst] at hEdge
    | some dstEnv =>
      rw [hDst] at hEdge
      simp only [Bool.and_eq_true, beq_iff_eq] at hEdge
      have hBound := bindParams_sound hEdge.1.1 hEdge.1.2 hBEnv
      exact cursorInv_of_block_entry hFuncOk hHnd hTb rfl hDst
        (dataLenEnv_le_sound hEdge.2 hBound)
        (by simp [LowerProofs.bindBlockParams, hRo])
        (by simp [LowerProofs.bindBlockParams, hStkLo])
        (by simp [LowerProofs.bindBlockParams, hStkHi])
  · intro _ _ hInv
    exact hInv
  · intro _ _ _ _ _ ih1 ihRest _ hInv
    exact ihRest (ih1 hInv)

/-- Segment induction also covers cursors suspended inside either call ABI. -/
theorem nested {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {a b : IRCursor}
    (checked : checkHelpers cert prog = true) (minSlots : cert.minSlots ≤ layout.slots.length)
    (host : CpiHostBounded layout h0) (path : IRReachWithCalls prog a b)
    {fc : FuncDataLenCert} (initial : Invariant cert layout prog h0 fc a) :
    ∃ f, Invariant cert layout prog h0 f b := by
  induction path with
  | refl => exact ⟨_, initial⟩
  | seg _ run ih =>
    obtain ⟨f, inv⟩ := ih
    exact ⟨f, segment checked minSlots host run inv⟩
  | enterCall _ stmts lookup _ block ih =>
    obtain ⟨_, inv⟩ := ih
    exact callee_entry_cursorInv checked inv stmts lookup block
  | enterCallTagWord _ stmts lookup _ block ih =>
    obtain ⟨_, inv⟩ := ih
    exact callee_entry_cursorInv_tagWord checked inv stmts lookup block

/-- Any cursor satisfying `Invariant` whose next statement is `s` obeys `StmtAccessInBounds`
    against the dynamic live account regions `layout.liveRegions c.st.mem`. -/
theorem nextInBounds {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {h0 : SvmMeta} {fcert : FuncDataLenCert}
    {c : IRCursor} {s : Stmt} {rest : List Stmt}
    (hInv : Invariant cert layout prog h0 fcert c) (hStmtsEq : c.stmts = s :: rest) :
    StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s := by
  rcases hInv with ⟨_, _, _, env, _, _, _, hStmts, _, hEnv, _, hStkLo, hStkHi⟩
  rw [hStmtsEq] at hStmts
  simp only [transferList] at hStmts
  cases hOne : transfer cert.minSlots fcert.rank prog.helpers.toList cert.helpers
      env s with
  | none => simp [hOne] at hStmts
  | some env1 =>
    obtain ⟨_, hOne, _⟩ := Option.map_eq_some_iff.mp hOne
    obtain ⟨env2, hOne⟩ : ∃ e, checkAndStepStmtCore cert.minSlots fcert.rank prog.helpers.toList
        cert.helpers env s = some e :=
      let ⟨e, he, _⟩ := Option.map_eq_some_iff.mp hOne
      ⟨e, he⟩
    have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hStkHi0 : c.st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat := by omega
    cases s with
    | load sz d base off =>
      simp only [checkAndStepStmtCore] at hOne
      split at hOne
      · cases hOne
      rename_i hOk
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hMa, _⟩ | hWalk
      · exact checkMemAccess_sound hEnv hMa
      · exact walkReadOk_sound hEnv hWalk
    | store sz base off _ | storeImm sz base off _ =>
      simp only [checkAndStepStmtCore] at hOne
      cases hMa : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) with
      | false => simp [hMa] at hOne
      | true => exact checkMemAccess_sound hEnv hMa
    | loadStack sz _ off | storeStack sz off _ | storeStackImm sz off _ =>
      have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
      have hoLe : off.toInt < 32768 := Int16.toInt_lt off
      have hw8 := rodataStride_le_8 sz
      have hAddr := signExt16_add_toNat (a := c.st.stackPtr) (off := off) (by omega) (by omega)
      exact access_in_bounds_below_acc (by omega)
    | syscall dst? sym args =>
      simp only [StmtAccessInBounds]
      simp only [checkAndStepStmtCore] at hOne
      by_cases hMemR : isMemReadSyscall sym = true
      · simp only [hMemR, ↓reduceIte]
        have hNotPure : isPureSyscall sym = false := by
          simp only [isMemReadSyscall, Bool.or_eq_true, beq_iff_eq] at hMemR
          rcases hMemR with rfl | rfl
          all_goals rfl
        simp only [hNotPure, Bool.false_eq_true, ↓reduceIte, hMemR] at hOne
        split at hOne
        · rename_i h1
          cases hk1 : env.getReg args[1] with
          | constVal lenVal =>
            rw [hk1] at hOne
            by_cases hChk : (decide (lenVal.toNat ≤ 1024) &&
                checkMemAccess env false (env.getReg args[0]) 0 lenVal.toNat) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
              have hLenEq : c.st.vregs args[1] = lenVal := by
                have hr := hEnv.hRegs args[1]
                rw [hk1] at hr
                exact hr
              have hMa : checkMemAccess env false (env.getReg args[0]) (0 : Int16).toInt
                  lenVal.toNat = true := hChk.2
              have hSound := checkMemAccess_sound_width hChk.1 hEnv hMa
              have hZero : c.st.vregs args[0] + signExt16 (0 : Int16) = c.st.vregs args[0] := by
                rw [show signExt16 (0 : Int16) = 0 from rfl, UInt64.add_zero]
              refine ⟨h1, ?_⟩
              simpa [hLenEq, hZero] using hSound
            · simp only [hChk] at hOne
              cases hOne
          | _ =>
            rw [hk1] at hOne
            cases hOne
        · cases hOne
      · simp only [hMemR]
        by_cases hStkSym : isStackOutSyscall sym = true
        · simp only [hStkSym, ↓reduceIte]
          have hNotPure : isPureSyscall sym = false := by
            simp only [isStackOutSyscall, Bool.or_eq_true, beq_iff_eq] at hStkSym
            rcases hStkSym with rfl | rfl
            all_goals rfl
          simp only [hNotPure, Bool.false_eq_true, ↓reduceIte, hMemR, hStkSym] at hOne
          split at hOne
          · rename_i h0Arg
            split at hOne
            · rename_i hStkReg
              have hReg0 : env.getReg args[0] = .stackPtr := eq_of_beq hStkReg
              have hPtr := hEnv.hRegs args[0]
              rw [hReg0] at hPtr
              rcases hPtr with ⟨_, hPtrHi⟩
              refine ⟨h0Arg, access_in_bounds_below_acc ?_⟩
              split
              all_goals omega
            · cases hOne
          · cases hOne
        · simp only [hStkSym]
          trivial
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
    | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | call _ _ _ | callTagWord _ _ _ _
    | rodataLoad _ _ _ _ _ | alloc _ _ => trivial

theorem fromArgs {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {args : List UInt64}
    (hProg : check cert prog = true)
    (hValid : ValidDataLenMemState cert layout prog x)
    (hInit : DataLenEnvHolds layout
      (DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens
        cert.entry.paramPreCpi)
      (initFuncIRState prog.entry args x.initMem x.initStackSp x.rodataBase prog.rodata))
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0) :
    Invariant cert layout prog x.hostState cert.entry
      { initCursor prog x b0 with
        st := initFuncIRState prog.entry args x.initMem x.initStackSp x.rodataBase prog.rodata } := by
  have hProg' := hProg
  simp only [check, Bool.and_eq_true] at hProg'
  rcases hProg' with ⟨⟨_, hEntryOk⟩, _⟩
  have hEntryOk' := hEntryOk
  simp only [verifyFunc, Bool.and_eq_true] at hEntryOk'
  rcases hEntryOk' with ⟨⟨⟨_, _⟩, hB0Chk⟩, checkedFlow⟩
  rw [show findBlockById? prog.entry.blocks.toList 0 = some b0 from hBlk0] at hB0Chk
  cases hEnv0 : assocGet cert.entry.blocks 0 with
  | none => simp [hEnv0] at hB0Chk
  | some env0 =>
    rw [hEnv0] at hB0Chk
    simp only [Bool.and_eq_true] at hB0Chk
    exact cursorInv_of_block_entry checkedFlow rfl hBlk0 rfl hEnv0
      (dataLenEnv_le_sound hB0Chk.2 hInit)
      (by simp [initFuncIRState, hValid.hRodata])
      (by simp [initFuncIRState, hValid.hStackLo])
      (by simp [initFuncIRState, hValid.hStackHi])

private theorem entry_cursorInv {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block}
    (hProg : check cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0) :
    Invariant cert layout prog x.hostState cert.entry (initCursor prog x b0) := by
  have hProg' := hProg
  simp only [check, Bool.and_eq_true] at hProg'
  exact fromArgs hProg hValid.toValidDataLenMemState
    (entry_init_env_holds hProg'.1.1 hValid) hBlk0

/-- Coverage of the next statement for the pinned nested operational semantics. -/
theorem sound {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} {b0 : Block} {c : IRCursor}
    (hProg : check cert prog = true)
    (hValid : ValidDataLenEntryState cert layout prog x)
    (hCpi : CpiHostBounded layout x.hostState)
    (hBlk0 : findBlock? prog.entry.blocks.toList 0 = some b0)
    (hReach : IRReachWithCalls prog (initCursor prog x b0) c) :
    (∃ env, DataLenEnvHolds layout env c.st) ∧
    (∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (layout.liveRegions c.st.mem) c.st s) := by
  have initial := entry_cursorInv hProg hValid hBlk0
  obtain ⟨_, inv⟩ := nested (Bool.and_eq_true_iff.mp hProg).2 hValid.hMinSlots hCpi hReach initial
  refine ⟨?_, fun _ _ eq => nextInBounds inv eq⟩
  obtain ⟨_, _, _, env, _, _, _, _, _, holds, _⟩ := inv
  exact ⟨env, holds⟩


set_option maxRecDepth 16384

private theorem coldHolds {l : DataLenLayout} {st : IRState}
    (live : l.LiveBoundsIntact st.mem) : DataLenEnvHolds l cold st := by
  refine ⟨live, ?_, fun _ => trivial, fun _ _ _ => Nat.zero_le _, ?_, Nat.zero_le _, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro _ h
    cases h
  · intro _ h
    cases h

/-- A certified continuation needs live sizes, but inherits no size, marker,
    or register facts from the execution before the CPI. -/
theorem tailSound {p : Program} {l : DataLenLayout} {f : Func} {b : Block}
    {fc : FuncDataLenCert} {st : IRState} {host : SvmMeta} {c : IRCursor}
    (ok : checkTail p f b fc = true)
    (block : findBlock? f.blocks.toList b.id = some b)
    (live : l.LiveBoundsIntact st.mem) (ro : st.rodataBase = l.rodataBase)
    (lo : 65536 ≤ st.stackPtr.toNat) (hi : st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat)
    (bounded : CpiHostBounded l host)
    (path : IRReachWithCalls p ⟨f, b.id, [], st, host⟩ c) :
    ∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (l.liveRegions c.st.mem) c.st s := by
  simp only [checkTail, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rank, term⟩, body⟩ := ok
  have start : Invariant (localCert fc) l p host fc ⟨f, b.id, [], st, host⟩ := by
    refine ⟨body, rfl, b, cold, cold, block, (by intro _ h; cases h), rfl, termSound term,
      coldHolds live, ro, lo, ?_⟩
    change st.stackPtr.toNat + 4096 * fc.rank + 66560 ≤ _
    rw [rank, Nat.mul_zero, Nat.add_zero]
    exact hi
  obtain ⟨_, inv⟩ := nested (cert := localCert fc) (by rfl) (Nat.zero_le _) bounded path start
  exact fun _ _ h => nextInBounds inv h

/-- The bound for a resumed block follows from the actual CPI transition.
    This also covers a new live length smaller than the old one. -/
theorem afterCpi {p : Program} {l : DataLenLayout} {f : Func} {b : Block}
    {fc : FuncDataLenCert} {st : IRState} {host nextHost : SvmMeta} {c : IRCursor}
    {dst : Option VReg} {args : Array VReg} {rv : UInt64} {mem : UInt64 → UInt8}
    (ok : checkTail p f b fc = true)
    (block : findBlock? f.blocks.toList b.id = some b)
    (live : l.LiveBoundsIntact st.mem) (ro : st.rodataBase = l.rodataBase)
    (lo : 65536 ≤ st.stackPtr.toNat) (hi : st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat)
    (bounded : CpiHostBounded l host)
    (call : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs st args)
      st.mem host = some (rv, mem, nextHost))
    (path : IRReachWithCalls p ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩ c) :
    ∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (l.liveRegions c.st.mem) c.st s := by
  have resized := bounded _ _ _ _ _ _ rfl call live
  have stable := syscall_cpi_preserves_handler call
  have afterBounded : CpiHostBounded l nextHost :=
    fun a m md r m' md' h => bounded a m md r m' md' (h.trans stable)
  refine tailSound ok block ?_ ?_ ?_ ?_ afterBounded path
  · cases dst <;> exact resized
  · cases dst <;> exact ro
  · cases dst <;> exact lo
  · cases dst <;> exact hi

/-- Link the executable site check to both the actual IR step and the
    safety of every reachable statement in the resumed continuation. -/
theorem siteSound {p : Program} {l : DataLenLayout} {f : Func} {b : Block} {i : Nat}
    {st : IRState} {host nextHost : SvmMeta} {c : IRCursor}
    {dst : Option VReg} {args : Array VReg} {rv : UInt64} {mem : UInt64 → UInt8}
    (ok : checkSite p f b i dst args = true)
    (live : l.LiveBoundsIntact st.mem) (ro : st.rodataBase = l.rodataBase)
    (lo : 65536 ≤ st.stackPtr.toNat) (hi : st.stackPtr.toNat + 66560 ≤ ACC_MEM_LO.toNat)
    (bounded : CpiHostBounded l host)
    (call : solanaSyscallSem.call "sol_invoke_signed_c" (evalCallArgs st args)
      st.mem host = some (rv, mem, nextHost))
    (path : IRReachWithCalls p ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩ c) :
    IRStep p ⟨f, b.id, b.stmts.toList.drop i, st, host⟩
      ⟨f, b.id, [], hostResult st dst rv mem, nextHost⟩ ∧
    ∀ s rest, c.stmts = s :: rest → StmtAccessInBounds (l.liveRegions c.st.mem) c.st s := by
  simp only [checkSite, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨block, suffix⟩, checked⟩ := ok
  refine ⟨.syscall (dst? := dst) (args := args) (sym := "sol_invoke_signed_c")
    (rest := []) (rv := rv) (mem' := mem) (env' := nextHost) suffix call, ?_⟩
  cases found : inferTail p f b with
  | none => rw [found] at checked; cases checked
  | some fc =>
    rw [found] at checked
    exact afterCpi (fc := fc) checked block live ro lo hi bounded call path

end Percolator.Verify.CpiBounds
