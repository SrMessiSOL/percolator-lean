import LeanSVM.Verify.DispatchRows
import Percolator.Futarchy.Impl.Resolve

/-! # Decision market settlement and veto for Incentives -/
set_option autoImplicit false

namespace Percolator.Futarchy
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def settle (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Settle.count
    (fun i => Handler.entry settleHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def cancel (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cancel.count
    (fun i => Handler.entry cancelHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows := [(0, settle), (1, cancel)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy
