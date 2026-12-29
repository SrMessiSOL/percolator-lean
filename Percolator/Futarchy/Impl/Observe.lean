import Percolator.Futarchy.Impl.ClockInit

/-! Slot-weighted prices. Both outcomes share one sampling clock. An overdue
    sample must precede any new trade, so it always sees pre-swap reserves. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Timed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open Percolator.Futarchy.Spot (Pool)

accounts Observe := pool, decision

structure Window where
  start : UInt64
  last : UInt64
  deadline : UInt64
  pass : Oracle
  fail : Oracle

open Observe in
@[inline] def window : Query (Fin count) 1 Window := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check (((← word pool 0) >>> 40) == 1) refused
  check (← same (Pool.q.decision pool) (.account decision)) refused
  check (← same (Decision.q.pool decision) (.account pool)) refused
  check ((← Decision.q.outcome decision) == 0) refused
  check ((← Decision.q.coveredThrough decision) == 0) refused
  return ⟨← Pool.q.startSlot pool, ← Pool.q.lastSlot pool, ← Decision.q.endSlot decision,
    ⟨⟨← Pool.q.pObsLo pool, ← Pool.q.pObsHi pool⟩, ⟨← Pool.q.pSumLo pool, ← Pool.q.pSumHi pool⟩⟩,
    ⟨⟨← Pool.q.fObsLo pool, ← Pool.q.fObsHi pool⟩, ⟨← Pool.q.fSumLo pool, ← Pool.q.fSumHi pool⟩⟩⟩

structure Sample where
  clock : Window
  interval : UInt64
  cap : Wide
  spot : Oracle
  base : UInt64
  quote : UInt64
  pBase : UInt64
  pQuote : UInt64
  fBase : UInt64
  fQuote : UInt64

structure Next where
  last : UInt64
  pass : Oracle
  fail : Oracle
  spot : Oracle

/-- The observation can change during the delay, but the price accumulator
    receives no weight for that part of the window. -/
@[inline] def weight (w : Window) (untilSlot : UInt64) : UInt64 :=
  let fromSlot := choose (w.last < w.start) w.start w.last
  choose (fromSlot < untilSlot) (untilSlot - fromSlot) 0

@[inline] def sample (due : Bool) (o : Oracle) (cap : Wide) (x y elapsed : UInt64) : Oracle :=
  let next := tick o cap x y elapsed
  ⟨selectWide due next.observed o.observed, selectWide due next.total o.total⟩

@[inline] def advance (v : Sample) (slot : UInt64) : Scalar Next := do
  let w := v.clock
  Scalar.require (w.last <= slot) refused
  Scalar.require (slot < w.deadline) refused
  Scalar.require (v.interval > 0) refused
  Scalar.require (v.base > 0 && v.quote > 0) refused
  Scalar.require (v.pBase > 0 && v.pQuote > 0) refused
  Scalar.require (v.fBase > 0 && v.fQuote > 0) refused
  let due := decide (v.interval <= slot - w.last)
  let elapsed := weight w slot
  return ⟨choose due slot w.last,
    sample due w.pass v.cap v.pBase v.pQuote elapsed,
    sample due w.fail v.cap v.fBase v.fQuote elapsed,
    sample due v.spot v.cap v.base v.quote elapsed⟩

open Observe in
@[inline] def sampleHandler (_ : UInt64) : Handler 1 (Fin count) 1 Sample Next where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (decision, Decision.account {})]
  errAlias := Err.invalidArgument
  read := do
    return ⟨← window, ← Pool.q.interval pool, ⟨← Pool.q.capLo pool, ← Pool.q.capHi pool⟩,
      ⟨⟨← Pool.q.sObsLo pool, ← Pool.q.sObsHi pool⟩, ⟨← Pool.q.sSumLo pool, ← Pool.q.sSumHi pool⟩⟩,
      ← Pool.q.base pool, ← Pool.q.quote pool, ← Pool.q.passBase pool, ← Pool.q.passQuote pool,
      ← Pool.q.failBase pool, ← Pool.q.failQuote pool⟩
  compute := advance
  fields := fun _ _ _ n => Pool.set [.lastSlot n.last,
    .pObsLo n.pass.observed.lo, .pObsHi n.pass.observed.hi, .pSumLo n.pass.total.lo, .pSumHi n.pass.total.hi,
    .fObsLo n.fail.observed.lo, .fObsHi n.fail.observed.hi, .fSumLo n.fail.total.lo, .fSumHi n.fail.total.hi,
    .sObsLo n.spot.observed.lo, .sObsHi n.spot.observed.hi, .sSumLo n.spot.total.lo, .sSumHi n.spot.total.hi]
  event := fun _ _ n => ⟨18, n.last, n.pass.observed.lo, n.fail.observed.lo, n.spot.observed.lo⟩

/-- Integrate only to the proposal's declared end slot. The time of the
    permissionless transaction cannot add weight to the last observation. -/
@[inline] def finish (w : Window) (slot : UInt64) : Scalar (Wide × Wide) := do
  Scalar.require (w.deadline <= slot) refused
  Scalar.require (w.last < w.deadline) refused
  Scalar.require (w.start < w.deadline) refused
  let elapsed := weight w w.deadline
  let duration := w.deadline - w.start
  return (twap w.pass elapsed duration, twap w.fail elapsed duration)

/-- The final extension is insufficient evidence by itself. Mark the gap
    so settlement can return FAIL and the DAO can reclaim its LP. -/
@[noinline] def sufficient (start last : UInt64) (yes no : Wide) : Bool :=
  start < last && (yes.lo != 0 || yes.hi != 0) && (no.lo != 0 || no.hi != 0)

@[inline] def covered (w : Window) : Bool :=
  sufficient w.start w.last w.pass.total w.fail.total

open Observe in
@[inline] def sealHandler (_ : UInt64) : Handler 1 (Fin count) 1 Window (Wide × Wide) where
  targets := fun _ => decision
  specs := [(pool, Pool.account {}), (decision, Decision.account {writable := true})]
  errAlias := Err.invalidArgument
  read := window
  compute := finish
  fields := fun _ w _ t => Decision.set [
    .header 0 (if covered w then 0 else 1) 0,
    .passLow t.1.lo, .passHigh t.1.hi, .failLow t.2.lo, .failHigh t.2.hi, .coveredThrough w.deadline]
  event := fun w _ t => ⟨19, t.1.lo, t.1.hi, t.2.lo, w.deadline⟩

end Percolator.Futarchy.Timed
