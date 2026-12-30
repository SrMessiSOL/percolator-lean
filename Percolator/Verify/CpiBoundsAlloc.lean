import LeanSVM.Compiler.AllocBound
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.DataLenBoundsSound

/-!
# Connecting the allocation certificate to account-data bounds

The optimized IR allocates temporary buffers by subtracting a running
byte count from stackCell. The resulting pointer is not the frame pointer.
Use the pinned allocation check both before and after the actual alloc.
The client must still prove that its base register denotes this allocation
and that non-allocation steps preserve the counter.
-/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds
open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.AllocBound

def checkArena (p : Program) : Bool :=
  let layout := ReplayLayout.inferFrame p
  checkFrameLayout layout p && checkAllocBound p layout.maxDepth

private theorem counterBound {depth : Nat} {st : IRState}
    (above : frameTop depth ≤ stackCell.toNat - taken st.mem) :
    taken st.mem ≤ stackCell.toNat := by
  unfold frameTop at above
  omega

/-- Reconstruct the actual address written by the allocation instruction,
    ruling out wraparound of both the byte count and the subtraction. -/
private theorem allocated {st out : IRState} {dst : VReg} {n : Int32}
    (run : evalIRStmt (.alloc dst n) st = some out) (nonneg : 0 ≤ n.toInt)
    (pre : taken st.mem ≤ stackCell.toNat) (post : taken out.mem ≤ stackCell.toNat) :
    (out.vregs dst).toNat = stackCell.toNat - taken out.mem ∧
    (out.vregs dst).toNat + n.toInt.toNat ≤ stackCell.toNat := by
  have cell : stackCell.toNat = 8590196728 := by decide
  have small := Int32.toInt_lt n
  unfold taken at pre
  have add := signExt32_add_toNat (a := loadBytes st.mem stackCell .b8) (imm := n)
    (by omega) (by omega)
  simp only [evalIRStmt, Option.some.injEq] at run
  subst out
  let total := loadBytes st.mem stackCell .b8 + signExt32 n
  change (loadBytes (storeBytes st.mem stackCell .b8 total) stackCell .b8).toNat ≤
    stackCell.toNat at post
  rw [loadBytes_storeBytes_b8_same] at post
  rw [IRState.setVReg_same]
  change (stackCell - total).toNat =
      stackCell.toNat - (loadBytes (storeBytes st.mem stackCell .b8 total) stackCell .b8).toNat ∧
    (stackCell - total).toNat + n.toInt.toNat ≤ stackCell.toNat
  rw [loadBytes_storeBytes_b8_same, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr post)]
  change (total.toNat : Int) = _ at add
  omega

/-- An in-range subaccess to a reachable allocation is above the deepest
    frame and below the account region, even if live lengths change.
    This theorem concerns the pointer produced by this particular alloc. -/
theorem arenaSlice {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {f fc d saved ss st host} {dst : VReg} {n : Int32} {out : IRState}
    {layout : DataLenLayout} {mem : UInt64 → UInt8} {off : Int16} {width : Nat}
    (checked : checkArena p = true)
    (zero : loadBytes x.initMem stackCell .b8 = 0)
    (valid : validateProgramRefinement p ec hs = true) (kept : CellKept p ec hs x)
    (reach : Reach p ec hs x f fc d saved (.stmts (.alloc dst n :: ss)) st host)
    (run : evalIRStmt (.alloc dst n) st = some out)
    (lo : 0 ≤ off.toInt) (hi : off.toInt + (width : Int) ≤ n.toInt) :
    frameTop (ReplayLayout.inferFrame p).maxDepth ≤ (out.vregs dst).toNat ∧
    AccountDataAccessInBounds (layout.liveRegions mem)
      (out.vregs dst + signExt16 off) width := by
  simp only [checkArena, Bool.and_eq_true] at checked
  have before := (alloc_stays_above_frames_of_validated
    checked.1 checked.2 zero valid kept reach).2
  have after := (alloc_stays_above_frames_of_validated
    checked.1 checked.2 zero valid kept (.plain reach run)).2
  obtain ⟨addr, endBound⟩ := allocated run (by omega) (counterBound before) (counterBound after)
  refine ⟨by rw [addr]; exact after, access_in_bounds_below_acc ?_⟩
  have cell : stackCell.toNat = 8590196728 := by decide
  have limit : stackCell.toNat ≤ ACC_MEM_LO.toNat := by decide
  have shifted := signExt16_add_toNat (a := out.vregs dst) (off := off) (by omega) (by omega)
  omega

end Percolator.Verify.CpiBounds
