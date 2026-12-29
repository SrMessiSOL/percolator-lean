import Percolator.FutarchyClaimsModule
import Percolator.FutarchySpotModule
import Percolator.Futarchy.Impl.LPRedeem

/-! One program owns the decision, claim records and DAO pool. The existing
    claim and governance opcodes stay unchanged. Spot moves to 6 through 10. -/
set_option autoImplicit false

namespace Percolator.Futarchy.LP
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def launch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Launch.count
    (fun i => Handler.entry launchHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def release (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Close.count
    (fun i => Handler.entry closeHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeemBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Redeem.count
    (fun i => Handler.entryPda ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff)
      (Redeem.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeemQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Redeem.count
    (fun i => Handler.entryPda ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff)
      (Redeem.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(0, settle), (1, cancel), (2, Claims.create), (3, Claims.split), (4, Claims.merge), (5, Claims.redeem),
   (6, Spot.initializePool), (7, Spot.sell), (8, Spot.buy), (9, Spot.collectBase), (10, Spot.collectQuote),
   (11, launch), (12, release), (13, redeemBase), (14, redeemQuote)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.LP
