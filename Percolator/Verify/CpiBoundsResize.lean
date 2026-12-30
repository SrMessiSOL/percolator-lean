/-
  SPDX-License-Identifier: Apache-2.0
  Uses the pinned lean-svm DataLenBoundsCpiTest resizing host and sample
  input. The entry passes the stack pointers to a forwarding helper and
  the syscall runs in the next frame.
-/
import Percolator.Verify.CpiBoundsExamples
import Percolator.Verify.CpiBoundsSound
import LeanSVM.Compiler.DataLenBoundsCpiTest

set_option autoImplicit false
namespace Percolator.Verify.CpiBounds.Examples
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds
open LeanSVM.Compiler.DataLenBounds.Tests LeanSVM.Compiler.DataLenBounds.CpiTests

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

private def child (c : IRCursor) (f : Func) : IRCursor where
  func := f
  bid := 0
  stmts := f.blocks[0]!.stmts.toList
  st := initFuncIRState f (arguments.toList.map c.st.vregs) c.st.mem
    (c.st.stackPtr + 4096) c.st.rodataBase c.st.rodataBytes
  env := c.env

private def resumeState (c : IRCursor) (mem : UInt64 → UInt8) : IRState :=
  ((c.st.setMem mem).setVReg 4 0).setVReg 9 0

/-- A real successful invocation changes the first account from 165 to
    100 bytes under two tagged calls. The caller reloads its length,
    reaches the eight-byte load at data offset 64 and executes it. Its
    safety follows from the new checker on the resized memory. -/
theorem nestedResize :
    let p := resizeProgram true true true
    sampleSlot0.curDataLen cpiTestInput.initMem = 165 ∧
    ∃ c last : IRCursor,
      c.stmts = [.load .b8 7 0 160] ∧ sampleSlot0.curDataLen c.st.mem = 100 ∧
      IRReachWithCalls p (initCursor p cpiTestInput p.entry.blocks[0]!) c ∧
      StmtAccessInBounds (sampleLayout1.liveRegions c.st.mem) c.st (.load .b8 7 0 160) ∧
      IRStep p c last ∧ last.Ret (last.st.vregs 7) c.st.mem c.env := by
  refine ⟨by decide, ?_⟩
  obtain ⟨mem, host, called, shrunk⟩ := cpi_resize_executes_and_shrinks
  let p := resizeProgram true true true
  let c0 := initCursor p cpiTestInput p.entry.blocks[0]!
  let c1 : IRCursor := { c0 with stmts := [.mov 2 1], st := c0.st.setVReg 1 165 }
  have readFirst : IRStep p c0 c1 := by
    have addr : c0.st.vregs 0 + signExt16 88 = sampleSlot0.basePtr + ABI.accDataLenOffset := by
      change ACC_MEM_LO + signExt16 88 = sampleSlot0.basePtr + ABI.accDataLenOffset
      decide
    have len : loadBytes cpiInitMem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 = 165 := by decide
    have same : c0.st.mem = cpiInitMem := rfl
    exact .plain rfl rfl (by simp only [evalIRStmt, addr, same, len])
  let c2 : IRCursor := { c1 with stmts := [], st := c1.st.setVReg 2 165 }
  have save : IRStep p c1 c2 := .plain rfl rfl rfl
  let c3 : IRCursor := { c2 with bid := 2, stmts := p.entry.blocks[2]!.stmts.toList }
  have enterCall : IRStep p c2 c3 := by
    have branch : evalIRTerm p.entry.blocks[0]!.term c2.st = .jump 2 #[] := by
      change (if CmpOp.ult.evalU64 165 165 then IRTermResult.jump 1 #[] else IRTermResult.jump 2 #[]) = _
      rfl
    exact .jump rfl (by rfl) branch (by rfl) rfl
  let a := c3.st.setVReg 10 (c3.st.stackPtr + signExt16 (-128))
  let b := a.setVReg 11 (a.stackPtr + signExt16 (-256))
  let args := ((b.setVReg 12 1).setVReg 13 0).setVReg 14 0
  let outer : IRCursor := { c3 with
    st := args, stmts := [invoke true "forward", .load .b8 5 0 88] }
  have prep : IRSegs p c3 outer :=
    .step (.plain rfl rfl rfl) (.step (.plain rfl rfl rfl) (.step (.plain rfl rfl rfl)
      (.step (.plain rfl rfl rfl) (.single (.plain rfl rfl rfl)))))
  let mid := child outer (forward true)
  let leaf := child mid (resize true)
  let before : IRCursor := { leaf with
    stmts := [.syscall (some 4) "sol_invoke_signed_c" arguments], st := leaf.st.setVReg 9 0 }
  let after : IRCursor := { before with
    stmts := [], st := hostResult before.st (some 4) 0 mem, env := host }
  have syscall : IRStep p before after := by
    refine .syscall rfl ?_
    have argValues : evalCallArgs before.st arguments =
        (0x200001000 - 128, 0x200001000 - 256, 1, 0, 0) := by decide
    have sameMem : before.st.mem = cpiInitMem := rfl
    have sameHost : before.env = cpiResizeMeta := rfl
    rw [argValues, sameMem, sameHost]
    exact called
  have runLeaf : IRSegs p leaf after := .step (.plain rfl rfl rfl) (.single syscall)
  have doneLeaf : after.RetTagWord 0 0 mem host :=
    ⟨rfl, (resize true).blocks[0]!, rfl, rfl, rfl, rfl⟩
  let up : IRCursor := { mid with stmts := [], st := resumeState mid mem, env := host }
  have runMid : IRStep p mid up :=
    .callTagWord (t := 4) (w := 9) (lbl := "resize") (args := arguments)
      (hf := resize true) (blk0 := (resize true).blocks[0]!) rfl rfl rfl rfl runLeaf doneLeaf
  have doneMid : up.RetTagWord 0 0 mem host :=
    ⟨rfl, (forward true).blocks[0]!, rfl, rfl, rfl, rfl⟩
  let resumed : IRCursor := { outer with
    stmts := [.load .b8 5 0 88], st := resumeState outer mem, env := host }
  have runOuter : IRStep p outer resumed :=
    .callTagWord (t := 4) (w := 9) (lbl := "forward") (args := arguments)
      (hf := forward true) (blk0 := (forward true).blocks[0]!) rfl rfl rfl rfl (.single runMid) doneMid
  let checked : IRCursor := { resumed with stmts := [], st := resumed.st.setVReg 5 100 }
  have reload : IRStep p resumed checked := by
    have addr : resumed.st.vregs 0 + signExt16 88 = sampleSlot0.basePtr + ABI.accDataLenOffset := by
      change ACC_MEM_LO + signExt16 88 = sampleSlot0.basePtr + ABI.accDataLenOffset
      decide
    have len : loadBytes resumed.st.mem (sampleSlot0.basePtr + ABI.accDataLenOffset) .b8 = 100 :=
      UInt64.toNat_inj.mp shrunk
    exact .plain rfl rfl (by simp only [evalIRStmt, addr, len])
  let c : IRCursor := { checked with bid := 3, stmts := [.load .b8 7 0 160] }
  have enterLoad : IRStep p checked c := by
    have branch : evalIRTerm p.entry.blocks[2]!.term checked.st = .jump 3 #[] := by
      change (if CmpOp.uge.evalU64 100 72 then IRTermResult.jump 3 #[] else IRTermResult.jump 1 #[]) = _
      rfl
    exact .jump rfl (by rfl) branch (by rfl) rfl
  have run : IRSegs p c0 c := .step readFirst (.step save (.step enterCall
    (prep.trans (.step runOuter (.step reload (.single enterLoad))))))
  have reach := irReachWithCalls_of_irSegs run
  have valid : ValidDataLenEntryState (resizeCertificate true) sampleLayout1 p cpiTestInput :=
    { hMinSlots := by decide
      hHeaders := cpiInitMem_headers_intact
      hIxHeaders := cpiInitMem_ixHeaders_intact
      hInputPtr := rfl
      hRodata := rfl
      hStackLo := by decide
      hStackHi := by decide }
  have safe := (sound (rechecked true true) valid cpi_resize_host_bounded
    (b0 := p.entry.blocks[0]!) rfl reach).2 (.load .b8 7 0 160) [] rfl
  let last : IRCursor := { c with
    stmts := [], st := c.st.setVReg 7 (loadBytes c.st.mem (c.st.vregs 0 + signExt16 160) .b8) }
  exact ⟨c, last, rfl, shrunk, reach, safe, .plain rfl rfl rfl,
    ⟨rfl, p.entry.blocks[3]!, rfl, rfl, rfl, rfl⟩⟩

end Percolator.Verify.CpiBounds.Examples
