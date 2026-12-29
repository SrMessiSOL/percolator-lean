import Percolator.Futarchy.Impl.CoupledMath

/-! The trade promises apply to the handler's actual scalar computation.
    Each possible resolution has an independent claim on the same spot assets. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.Live Percolator.Futarchy.LP

def curveHolds (p q : Leg) : Prop :=
  0 < q.base ∧ 0 < q.quote ∧
  p.base.toNat * p.quote.toNat ≤ q.base.toNat * q.quote.toNat

def coinTotal (s c : Leg) : Nat :=
  s.base.toNat + s.baseFees.toNat + (c.base.toNat + c.baseFees.toNat)

def cashTotal (s c : Leg) : Nat :=
  s.quote.toNat + s.quoteFees.toNat + (c.quote.toNat + c.quoteFees.toNat)

def paidInFull (buy : Bool) (s c t d : Leg) (paid received : UInt64) : Prop :=
  if buy then
    cashTotal t d = cashTotal s c + paid.toNat ∧ coinTotal t d + received.toNat = coinTotal s c
  else
    coinTotal t d = coinTotal s c + paid.toNat ∧ cashTotal t d + received.toNat = cashTotal s c

/-- Both outcomes account for a spot trade. Only the selected outcome
    accounts for a conditional trade. The other total stays unchanged.
    Trading fees count toward solvency, but never toward the curve product. -/
def CoupledTrade : Prop :=
  ∀ (p : Pools) (market : UInt8) (buy : Bool) (gross minimum bps : UInt64) (t : Trade),
    (trade p market buy gross minimum bps).eval = .ok t →
    market ≤ 2 ∧ bps.toNat ≤ 10000 ∧ minimum ≤ t.out ∧
    curveHolds p.spot t.pools.spot ∧ curveHolds p.pass t.pools.pass ∧ curveHolds p.fail t.pools.fail ∧
    paidInFull buy p.spot p.pass t.pools.spot t.pools.pass
      (if market = 2 then 0 else gross) (if market = 2 then 0 else t.out) ∧
    paidInFull buy p.spot p.fail t.pools.spot t.pools.fail
      (if market = 1 then 0 else gross) (if market = 1 then 0 else t.out)

/-- The selected size is a whole number of steps, never larger than the direct output. -/
def ArbitrageSize : Prop := ∀ (p : Book) (spot : Bool) (direct : UInt64),
  let size := (search p spot (direct / 100) 0 0 100).toNat
  size ≤ direct.toNat ∧ ∃ n : Nat, n ≤ 100 ∧ size = n * (direct.toNat / 100)

end Percolator.Futarchy.Audit
