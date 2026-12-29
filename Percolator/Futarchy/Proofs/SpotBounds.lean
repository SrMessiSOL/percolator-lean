import Percolator.Futarchy.Audit.SpotBounds
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Spot

theorem spotInitBounds : SpotInitBounds := by
  intro sig slot
  constructor
  · dsl_bounded initHandler sig slot
  · dsl_safe initHandler sig slot

theorem spotSwapBounds : SpotSwapBounds := by
  intro buy sig slot
  constructor
  · cases buy
    · dsl_bounded Swap.handler false sig slot
    · dsl_bounded Swap.handler true sig slot
  · dsl_safe Swap.handler buy sig slot

theorem spotSweepBounds : SpotSweepBounds := by
  intro isQuote sig slot
  constructor
  · cases isQuote
    · dsl_bounded Sweep.handler false sig slot
    · dsl_bounded Sweep.handler true sig slot
  · dsl_safe Sweep.handler isQuote sig slot

end Percolator.Futarchy.Proofs
