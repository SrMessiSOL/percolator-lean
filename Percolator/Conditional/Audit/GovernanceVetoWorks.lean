import Percolator.Conditional.Audit.GovernanceVeto

/-! # Calling op 22

The CPI premises are local to the two instructions. If SPL runs, the
distributor must accept after the burn, with enough stack for its frame.
If neither runs there is no callback premise. The proof of successful
completion also establishes transaction-end synchronization.
-/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Percolator.Conditional.Audit.GovernanceVetoWorks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto

def BeforeCalls (d : Call) (s : Challenge.State) (r : Close.Result) (before : SvmState) : Prop :=
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let h := Challenge.finish (gate.signer d.inputs) d.c.slot
  before.cpiHandler = d.cpi ∧ before.callerProgramId = pubkeyToBytes d.pid ∧
  SameRecord d.start before ∧ before.sysvars = d.c.sysvars ∧ before.stackSp = STACK_MEM_HI - 184 ∧
  MemStackOr b.sPre before (dirtyData b (slotsListN 4 fun i => prefixIndex count d.enough (h.targets i))) ∧
  Wrote d.c (commitIx d.c d.metas d.sg before) d.pid (changes d s r)

def Ready (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  let p := trailingCursor (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid)
    (prefixIndex count d.enough) count
  ∀ before, BeforeCalls d s r before →
    ∃ mid : SvmState,
      (if r.burn != 0 then
        burnCall.toAfterSigned (gate.signer d.inputs) s d.c.slot r p before = .ok () mid
       else before = mid) ∧
      (Challenge.deliver r.outcome s.clock.scheduled = true →
        (STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
        ∃ done, (Challenge.revoke (opcode s)).toAfter s d.c.slot r p mid = .ok () done)

def Works : Prop := ∀ (d : Call) (s : Challenge.State) (r : Close.Result),
  1 ≤ d.ix.size → gate.bounded d.inputs → Observed d s r → Ready d s r → d.ok

def WorksQuiet : Prop := ∀ (d : Call) (s : Challenge.State) (r : Close.Result),
  1 ≤ d.ix.size → gate.bounded d.inputs → Observed d s r →
  r.burn = 0 → Challenge.deliver r.outcome s.clock.scheduled = false → d.ok

def Promises : Prop := Works ∧ WorksQuiet

end Percolator.Conditional.Audit.GovernanceVetoWorks
