import Percolator.FutarchyModule
import Percolator.Futarchy.Impl.ClaimTrade

/-! Extend the settlement program so the exact FDEC account that settles
    a GVRP also decides which claim is redeemable. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Claims
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def create (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Init.count
    (fun i => Handler.entryPda (authorityOf Init.record Init.authority) initHandler Err.invalidArgument (input := i))
    Err.invalidArgument input)

def split (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.split Err.invalidArgument (input := i)) Err.invalidArgument input)

def merge (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.merge Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeem (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.redeem Err.invalidArgument (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(0, settle), (1, cancel), (2, create), (3, split), (4, merge), (5, redeem)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Claims
