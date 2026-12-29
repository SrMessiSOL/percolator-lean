import Percolator.Futarchy.Impl.SeedPool
import Percolator.Futarchy.Impl.SpotTrade

/-! The declared account sizes cover all reads and writes of each pool update.
    The SPL transfers requested after an update are covered separately. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM.Verify.DslPdaExt Percolator.Futarchy.Spot

def SpotBindBounds : Prop := ∀ (sig : PdaSigner (Fin Seed.Bind.count)) (slot : UInt64),
  (Seed.bindHandler sig slot).toUpdateN.Bounded ∧ (Seed.bindHandler sig slot).toUpdateN.Safe

def SpotSwapBounds : Prop := ∀ (buy : Bool) (sig : PdaSigner (Fin Swap.count)) (slot : UInt64),
  (Swap.handler buy sig slot).toUpdateN.Bounded ∧ (Swap.handler buy sig slot).toUpdateN.Safe

def SpotSweepBounds : Prop := ∀ (isQuote : Bool) (sig : PdaSigner (Fin Sweep.count)) (slot : UInt64),
  (Sweep.handler isQuote sig slot).toUpdateN.Bounded ∧ (Sweep.handler isQuote sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
