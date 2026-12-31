import Percolator.Conditional.Program
import Percolator.GovernanceModule
import Percolator.Reward.Audit.ClaimArrives
import LeanSVM.Verify.HandlerMeets

/-!
# Calls shared with Reward and Governance

For a call with the indicated byte, compare the entire result in the
same Solana state, with the same accounts, clock and programs to call.
Equality covers rejection, memory, return data and inner calls. Each
user of an ordinary auction can read the six Reward pages as written.
This is a fact about one instruction, not a claim that all histories
including conditional orders are histories of the standalone program.

For opening the realm and creating a proposal the opcode differs. We
compare with Governance's actual row after selection. The 75-byte
proposal format and its checks on supply and proposal kind are shared.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Shared
open LeanSVM LeanSVM.Verify

/-- Any of the six ordinary auction calls has exactly Reward's behaviour. -/
def Ordinary : Prop := ∀ op ∈ ([0, 1, 2, 3, 4, 5] : List UInt8),
  Attempt.Routes dispatch op Percolator.Reward.Handlers.dispatch

/-- The same nine-account request, addressed to the shared Reward entry. -/
def request (d : Attempt dispatch 5 9) : Percolator.Reward.Audit.Collect.Call :=
  ⟨d.c, d.pid, d.sg, d.ix, d.metas, d.cpi, d.linked, d.returns, d.enough, d.fits, d.opcode,
    d.policy, d.unlinked⟩

/-- Op 5 works under Reward's conditions. With a real Core and a positive
    claim, exactly the accrued amount moves from the DEX to the quote vault. -/
def Collection : Prop := ∀ d : Attempt dispatch 5 9,
  let a := request d
  (a.Allowed → a.Grants → (a.claim ≠ 0 → a.CoreWouldTake ∧ a.CoreAnswers) → d.ok) ∧
  (d.ok → a.claim ≠ 0 → Percolator.Reward.Audit.Collect.CoreIsDeployed a →
    (Percolator.Rec.Market.readBytes (d.committed.acctOrEmpty a.market.key).data).rewardAccrued = 0 ∧
    (d.committed.acctOrEmpty a.dexVault.key).splAmount.toNat + a.claim.toNat = a.dexVault.old.splAmount.toNat ∧
    Percolator.Core.Audit.OnlyBalance a.quoteVault.old (d.committed.acctOrEmpty a.quoteVault.key) ∧
    (d.committed.acctOrEmpty a.quoteVault.key).splAmount.toNat = a.quoteVault.old.splAmount.toNat + a.claim.toNat)

/-- The realm and proposal constructors are the original governance handlers. -/
def Constructors : Prop :=
  Attempt.Routes dispatch 6 Percolator.GovernanceModule.handleInitGovRealm ∧
  Attempt.Routes dispatch 7 Percolator.GovernanceModule.handleCreateProposal

end Percolator.Conditional.Audit.Shared
