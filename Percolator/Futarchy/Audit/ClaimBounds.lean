import Percolator.Futarchy.Impl.ClaimTrade

/-! The declared account sizes cover the reads and writes of each claim
    update. These promises concern the handler up to the SPL calls. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM.Verify.DslPdaExt Percolator.Futarchy.Claims

def ClaimInitBounds : Prop := ∀ (sig : PdaSigner (Fin Init.count)) (slot : UInt64),
  (initHandler sig slot).toUpdateN.Bounded ∧ (initHandler sig slot).toUpdateN.Safe

def ClaimSplitBounds : Prop := ∀ (sig : PdaSigner (Fin Move.count)) (slot : UInt64),
  (Move.split sig slot).toUpdateN.Bounded ∧ (Move.split sig slot).toUpdateN.Safe

def ClaimMergeBounds : Prop := ∀ (sig : PdaSigner (Fin Move.count)) (slot : UInt64),
  (Move.merge sig slot).toUpdateN.Bounded ∧ (Move.merge sig slot).toUpdateN.Safe

def ClaimRedeemBounds : Prop := ∀ (sig : PdaSigner (Fin Move.count)) (slot : UInt64),
  (Move.redeem sig slot).toUpdateN.Bounded ∧ (Move.redeem sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
