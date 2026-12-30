import Percolator.Conditional.Veto
import Percolator.Conditional.Custody
import Percolator.Conditional.Orders
import Percolator.Conditional.Settlement
import Percolator.Conditional.Clock

/-! Standalone research entry. The first five instructions are Reward's
    ordinary buyback, using the same configuration and token accounts. -/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify

open Percolator.Reward.Handlers in
def rows : CheckedDispatch.OpcodeRows :=
  [(0, handleInitReward), (1, startEpochEntry), (2, handleSubmitBid),
   (3, settleEpochEntry), (4, claimQuoteEntry), (5, collect), (6, openRealm),
   (7, propose), (8, configure), (9, openDecision),
   (10, openPosition), (11, depositQuote), (12, depositCoin), (13, withdrawQuote),
   (14, withdrawCoin), (15, openBooks), (16, placeOrder), (17, sealBook),
   (18, combineBooks), (19, finishDecision), (20, postOrder), (21, openVeto), (22, finishVeto),
   (23, releaseVeto), (24, openAddition), (25, releaseRemainder)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Conditional
