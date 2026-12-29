import Percolator.Futarchy.Audit.ClaimBounds
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Claims

theorem claimInitBounds : ClaimInitBounds := by
  intro sig slot
  constructor
  · dsl_bounded initHandler sig slot
  · dsl_safe initHandler sig slot

theorem claimSplitBounds : ClaimSplitBounds := by
  intro sig slot
  constructor
  · dsl_bounded Move.split sig slot
  · dsl_safe Move.split sig slot

theorem claimMergeBounds : ClaimMergeBounds := by
  intro sig slot
  constructor
  · dsl_bounded Move.merge sig slot
  · dsl_safe Move.merge sig slot

theorem claimRedeemBounds : ClaimRedeemBounds := by
  intro sig slot
  constructor
  · dsl_bounded Move.redeem sig slot
  · dsl_safe Move.redeem sig slot

end Percolator.Futarchy.Proofs
