import LeanSVM.Verify.BurnAccepted
import Percolator.Conditional.Audit.GovernanceDelivery
import Percolator.Conditional.Audit.GovernanceVetoWorks

/-! # Delivery following an SPL burn

For the second CPI we ask for a frame property of the first: the token
instruction can modify the escrow and mint data, but preserves the rest
of the transaction's layout, the caller context and the available stack
for cancellation. This is not an assumption about Incentives' answer.
The escrow balance and supply decrease by the burn amount both at the
boundary between calls and at the final commit of the veto.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Percolator.Conditional.Audit.GovernanceBurn
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceDelivery
open Percolator.Conditional.Audit.GovernanceVetoWorks (BeforeCalls)

def Combined (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  d.ok ∧ Observed d s r ∧ r.burn ≠ 0 ∧ r.outcome = 1 ∧ s.clock.scheduled = true

noncomputable def dirty (d : Call) : List (Fin d.metas.length) :=
  let h := Challenge.finish (gate.signer d.inputs) d.c.slot
  let idx := prefixIndex count d.enough
  idx escrow :: idx mint :: slotsListN 4 (fun i => idx (h.targets i))

def TokenFrame (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
  let p := trailingCursor b (prefixIndex count d.enough) count
  ∀ before mid, BeforeCalls d s r before →
    burnCall.toAfterSigned (gate.signer d.inputs) s d.c.slot r p before = .ok () mid →
    MemStackOr b.sPre mid (dirtyData b (dirty d)) ∧
    (STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    mid.callerSlotPrivileges = before.callerSlotPrivileges ∧ mid.cpiHandler = before.cpiHandler ∧
    mid.sysvars = before.sysvars

def Burned (d : Call) (r : Close.Result) (paid : Chain) : Prop :=
  (paid.acctOrEmpty (d.key escrow)).splAmount.toNat + r.burn.toNat =
    (d.c.acctOrEmpty (d.key escrow)).splAmount.toNat ∧
  (paid.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
    (d.c.acctOrEmpty (d.key mint)).splSupply.toNat

/-- Neither token account is passed to the distributor. -/
def Acceptance : Prop := ∀ (d : Call) (s : Challenge.State) (r : Close.Result),
  Combined d s r → TokenFrame d s r → pubkeyToBytes (d.key distributor) ∈ d.linked →
    Burned d r d.committed ∧ ∃ paid : Chain, paid.sysvars = d.c.sysvars ∧ Burned d r paid ∧
      AcceptedAll d.cpi (d.key distributor) [opcode s] (sent d (opcode s)) d.pid [] paid d.committed

end Percolator.Conditional.Audit.GovernanceBurn
