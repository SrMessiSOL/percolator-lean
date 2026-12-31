import Percolator.Conditional.Program
import Percolator.GovernanceModule
import LeanSVM.Verify.HandlerMeets

/-!
# Calls shared with Reward and Governance

For a call with the indicated byte, compare the entire result in the
same Solana state, with the same accounts, clock and programs to call.
Equality covers rejection, memory, return data and inner calls. Each
user of an ordinary auction can read the five Reward pages as written.
This is a fact about one instruction, not a claim that all histories
including conditional orders are histories of the standalone program.

For opening the realm and creating a proposal the opcode differs. We
compare with Governance's actual row after selection. The 75-byte
proposal format and its checks on supply and proposal kind are shared.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Shared
open LeanSVM LeanSVM.Verify

/-- Any of the five ordinary auction calls has exactly Reward's behaviour. -/
def Ordinary : Prop := ∀ op ∈ ([0, 1, 2, 3, 4] : List UInt8),
  Attempt.Routes dispatch op Percolator.Reward.Handlers.dispatch

/-- The realm and proposal constructors are the original governance handlers. -/
def Constructors : Prop :=
  Attempt.Routes dispatch 6 Percolator.GovernanceModule.handleInitGovRealm ∧
  Attempt.Routes dispatch 7 Percolator.GovernanceModule.handleCreateProposal

end Percolator.Conditional.Audit.Shared
