import LeanSVM.Verify.DispatchRows
import Percolator.Futarchy.Impl.SpotTrade

/-! DAO spot trading between proposals. The signed pool is the seed of its vault authority. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Spot
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def initializePool (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Init.count
    (fun i => Handler.entryPda (authorityOf Init.pool Init.authority) initHandler Err.invalidArgument (input := i))
    Err.invalidArgument input)

def sell (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((authorityOf Swap.pool Swap.authority).storedBump Swap.pool Pool.bumpOff)
      (Swap.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def buy (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((authorityOf Swap.pool Swap.authority).storedBump Swap.pool Pool.bumpOff)
      (Swap.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

def collectBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Sweep.count
    (fun i => Handler.entryPda ((authorityOf Sweep.pool Sweep.authority).storedBump Sweep.pool Pool.bumpOff)
      (Sweep.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def collectQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Sweep.count
    (fun i => Handler.entryPda ((authorityOf Sweep.pool Sweep.authority).storedBump Sweep.pool Pool.bumpOff)
      (Sweep.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows := [(0, initializePool), (1, sell), (2, buy), (3, collectBase), (4, collectQuote)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Spot
