import Percolator.Futarchy.Impl.CoupledMath
import Percolator.Futarchy.Impl.LiveTokens

/-! The active pool is the single source of reserves, fees and the swap rate.
    All transfers commit in the transaction that writes the three ledgers. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Live
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Spot (Pool)

@[inline] def reserves {n l : Nat} (p : Fin n) : Query (Fin n) l Pools := do
  return ⟨⟨← Pool.q.base p, ← Pool.q.quote p, ← Pool.q.baseFees p, ← Pool.q.quoteFees p⟩,
    ⟨← Pool.q.passBase p, ← Pool.q.passQuote p, ← Pool.q.passBaseFees p, ← Pool.q.passQuoteFees p⟩,
    ⟨← Pool.q.failBase p, ← Pool.q.failQuote p, ← Pool.q.failBaseFees p, ← Pool.q.failQuoteFees p⟩⟩

structure Order where
  payment : Swap.Payment
  pools : Pools
  rate : UInt64
  interval : UInt64
  last : UInt64

/-- An interval of zero is available only to the isolated swap test entry.
    Timed launch always requires a configured positive interval. -/
@[noinline] def observed (slot last interval : UInt64) : Bool :=
  interval == 0 || (last <= slot && slot - last < interval)

open Swap in
@[inline] def swapHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 19 Order Trade where
  targets := fun _ => pool
  specs := Swap.specs
  distinct := Swap.distinct
  errAlias := Err.invalidArgument
  read := do
    return ⟨← Swap.read sig, ← reserves pool, ← Pool.q.bps pool,
      ← Pool.q.interval pool, ← Pool.q.lastSlot pool⟩
  compute := fun v slot => do
    let a := v.payment
    Scalar.require (slot < a.deadline) refused
    Scalar.require (observed slot v.last v.interval) refused
    trade v.pools a.market a.buy a.gross a.minimum v.rate
  fields := fun _ _ _ t =>
    let s := t.pools.spot
    let p := t.pools.pass
    let f := t.pools.fail
    Pool.set [.base s.base, .quote s.quote, .baseFees s.baseFees, .quoteFees s.quoteFees,
      .passBase p.base, .passQuote p.quote, .passBaseFees p.baseFees, .passQuoteFees p.quoteFees,
      .failBase f.base, .failQuote f.quote, .failBaseFees f.baseFees, .failQuoteFees f.quoteFees]
  after := fun v slot t p => Swap.pay sig v.payment slot t.out p
  -- The instruction carries the venue and side. Avoid carrying either
  -- discriminator across the three transfer branches for event logging.
  event := fun _ _ _ => ⟨15, 0, 0, 0, 0⟩

end Percolator.Futarchy.Live
