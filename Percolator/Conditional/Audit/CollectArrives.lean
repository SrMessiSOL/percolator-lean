import Percolator.Conditional.Audit.Collect
import Percolator.Reward.Audit.ClaimArrives

/-! # The source of free quote in op 5

One successful collection takes the accrued reward out of the DEX vault,
clears that counter in Core and credits the same amount in the Reward
vault and in rollover. The amounts are in quote atoms.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.CollectArrives
open LeanSVM LeanSVM.Verify
open Percolator.Reward.Handlers.Start Percolator.Conditional.Audit.Collect
open Percolator.Reward.Rec (Reward)

/-- As for StartEpoch, the recorded Core program runs the specified
    entry point and the runtime returns its writes to the caller. -/
def CoreIsDeployed (d : Call) : Prop :=
  Deployed (d.key core) Percolator.Core.program d.cpi d.linked

def accrued (d : Call) (c : Chain) : UInt64 :=
  (Percolator.Rec.Market.readBytes (c.acctOrEmpty (d.key market)).data).rewardAccrued

def reward (d : Call) (c : Chain) : Reward :=
  Reward.readBytes (c.acctOrEmpty (d.key config)).data

def Arrives : Prop := ∀ d : Call, d.ok → CoreIsDeployed d →
  d.key core = (reward d d.c).percProg ∧ d.key market = (reward d d.c).market ∧
  d.key quoteVault = (reward d d.c).quoteVault ∧
  0 < accrued d d.c ∧ accrued d d.committed = 0 ∧
  (d.committed.acctOrEmpty (d.key dexVault)).splAmount.toNat + (accrued d d.c).toNat =
    (d.c.acctOrEmpty (d.key dexVault)).splAmount.toNat ∧
  Percolator.Core.Audit.OnlyBalance (d.c.acctOrEmpty (d.key quoteVault))
    (d.committed.acctOrEmpty (d.key quoteVault)) ∧
  (d.committed.acctOrEmpty (d.key quoteVault)).splAmount.toNat =
    (d.c.acctOrEmpty (d.key quoteVault)).splAmount.toNat + (accrued d d.c).toNat ∧
  (reward d d.committed).rollover.toNat = (reward d d.c).rollover.toNat + (accrued d d.c).toNat ∧
  reward d d.committed = { reward d d.c with rollover := (reward d d.committed).rollover }

end Percolator.Conditional.Audit.CollectArrives
