import Percolator.FutarchyLPModule
import Percolator.Futarchy.Impl.Live

/-! Active spot and conditional trading under the DAO pool's own authority. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Live
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

-- Scope the elaboration budget to expansion of the signed 26-account handler.
set_option maxHeartbeats 1200000 in
def exchange (input : Ptr) : SolanaM Unit :=
  unroll_entry [Swap.specs, Swap.distinct, Swap.pay, Swap.claim, Swap.receiveInput, Swap.payOutput]
    (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((Spot.authorityOf Swap.pool Swap.authority).storedBump Swap.pool Spot.Pool.bumpOff)
      swapHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def emptyClaim (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Claims.Move.count
    (fun i => Handler.entry Swap.emptyHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(0, settle), (1, cancel), (2, Claims.create), (3, Claims.split), (4, Claims.merge), (5, Claims.redeem),
   (6, Spot.initializePool), (7, Spot.sell), (8, Spot.buy), (9, Spot.collectBase), (10, Spot.collectQuote),
   (11, LP.launch), (12, LP.release), (13, LP.redeemBase), (14, LP.redeemQuote), (15, exchange),
   (22, emptyClaim)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Live
