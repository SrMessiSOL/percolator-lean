import LeanSVM.Verify.DslArithU128Core
import Percolator.Futarchy.Impl.LPMath
import Percolator.Futarchy.Impl.SpotMath

/-! MetaDAO's three-pool swap and bounded internal arbitrage. The only
    external inputs are venue, direction, gross input and minimum output.
    The pool supplies the common rate. All trial swaps are fee free. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Live
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator.Futarchy.LP (Leg)

@[noinline] def selectWord (b : Bool) (x y : UInt64) : UInt64 := if b then x else y

structure Pools where
  spot : Leg
  pass : Leg
  fail : Leg

structure Trade where
  pools : Pools
  out : UInt64

/-- Internally, base is the input and quote is the output. Flip back once at the end. -/
@[inline] def pick (b : Bool) (x y : Leg) : Leg :=
  ⟨selectWord b x.base y.base, selectWord b x.quote y.quote,
   selectWord b x.baseFees y.baseFees, selectWord b x.quoteFees y.quoteFees⟩

@[inline] def orient (buy : Bool) (p : Leg) : Leg :=
  pick buy ⟨p.quote, p.base, p.quoteFees, p.baseFees⟩ p

/-- A zero amount is also the no-arbitrage path. A wrapped denominator
    is never divided by. Each accepted allocation is checked again below. -/
@[noinline] def fill (x y qty : UInt64) : UInt64 :=
  let d := x + qty
  if d <= qty then 0 else divU128Quot (mulHi64 qty y) (qty * y) d

/-- Reserves immediately after the direct trade, with the chosen outcome
    first for a conditional trade. The search never mutates this snapshot. -/
structure Book where
  sx : UInt64
  sy : UInt64
  ax : UInt64
  ay : UInt64
  bx : UInt64
  by_ : UInt64

/-- For a conditional trade, sell on both outcomes, merge the matching
    output and buy on spot. Re-sell unmatched input on its own curve. -/
@[inline] def conditionalGain (p : Book) (q : UInt64) : UInt64 :=
  let a := fill p.ay p.ax q
  let b := fill p.by_ p.bx q
  let common := selectWord (a < b) a b
  let s := fill p.sx p.sy common
  let extra := fill (p.ax - a) (p.ay + q) (a - common)
  if s < q || p.by_ + q < q then 0 else s - q + extra

/-- For a spot trade, sell on spot, buy both outcomes and merge the common output. -/
@[inline] def spotGain (p : Book) (q : UInt64) : UInt64 :=
  let s := fill p.sy p.sx q
  let a := fill p.ax p.ay s
  let b := fill p.bx p.by_ s
  let common := selectWord (a < b) a b
  if common < q then 0 else common - q

/-- Try multiples of floor(direct / 100), stopping at the first non-improvement.
    Only the winning size is retained. The final route uses that exact size. -/
def search (p : Book) (spot : Bool) (step size gain fuel : UInt64) : UInt64 :=
  if h : fuel = 0 then size else
    let q := size + step
    let next := if spot then spotGain p q else conditionalGain p q
    if next <= gain then size else search p spot step q next (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have positive : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun e => h (UInt64.toNat_inj.mp e))
  have lo : (1 : UInt64) ≤ fuel := UInt64.le_iff_toNat_le.mpr positive
  rw [UInt64.toNat_sub_of_le, show (1 : UInt64).toNat = 1 from rfl]
  · omega
  · exact lo

/-- Profit in excess of what the trader can use accrues to the corresponding
    conditional fee ledger. Only the winning ledger will return to spot. -/
@[inline] def routeSpot (s a b : Leg) (q direct : UInt64) : Trade :=
  let x := fill s.quote s.base q
  let u := fill a.base a.quote x
  let v := fill b.base b.quote x
  let common := selectWord (u < v) u v
  let spot := {s with base := s.base - x, quote := s.quote + q}
  let first := {a with base := a.base + x, quote := a.quote - u, quoteFees := a.quoteFees + (u - common)}
  let second := {b with base := b.base + x, quote := b.quote - v, quoteFees := b.quoteFees + (v - common)}
  ⟨⟨spot, first, second⟩, direct + (common - q)⟩

@[inline] def routeConditional (s a b : Leg) (q direct : UInt64) : Trade :=
  let u := fill a.quote a.base q
  let v := fill b.quote b.base q
  let common := selectWord (u < v) u v
  let y := fill s.base s.quote common
  let r := fill (a.base - u) (a.quote + q) (u - common)
  let t := fill (b.base - v) (b.quote + q) (v - common)
  let spot := {s with base := s.base + common, quote := s.quote - y}
  let first := {a with base := a.base - common, quote := a.quote + q - r}
  let second := {b with base := b.base - common, quote := b.quote + q - t, quoteFees := b.quoteFees + (y - q + t)}
  ⟨⟨spot, first, second⟩, direct + (y - q + r)⟩

@[noinline] def productOK (x y u v : UInt64) : Bool :=
  let old := mulHi64 x y
  let new := mulHi64 u v
  x > 0 && y > 0 && u > 0 && v > 0 && (old < new || (old == new && x * y <= u * v))

@[inline] def total (x f y g : UInt64) : Scalar UInt64 := do
  let a ← checkedAdd x f
  let b ← checkedAdd y g
  checkedAdd a b

/-- Account for both assets separately in either resolution, including every fee. -/
@[inline] def conserve (s a t b : Leg) (input output : UInt64) : Scalar Unit := do
  let x ← total s.base s.baseFees a.base a.baseFees
  let y ← total s.quote s.quoteFees a.quote a.quoteFees
  let u ← total t.base t.baseFees b.base b.baseFees
  let v ← total t.quote t.quoteFees b.quote b.quoteFees
  let paid ← checkedAdd x input
  let left ← checkedSub y output
  Scalar.require (paid == u) Err.invalidArgument
  Scalar.require (left == v) Err.invalidArgument

/-- 0 spot, 1 PASS, 2 FAIL. Normalize the requested venue and direction to
    keep a single implementation of the two arbitrage routes. -/
@[inline] def trade (s : Pools) (market : UInt8) (buy : Bool) (gross minimum bps : UInt64) :
    Scalar Trade := do
  Scalar.require (market <= 2) Err.invalidArgument
  let isSpot := market == 0
  let isFail := market == 2
  let z := orient buy s.spot
  let a := orient buy (pick isFail s.fail s.pass)
  let b := orient buy (pick isFail s.pass s.fail)
  let p := pick isSpot z a
  let net ← Spot.netIn gross bps
  let direct ← Spot.amountOut p.base p.quote net
  Scalar.require (direct > 0) Err.invalidArgument
  let fees ← checkedAdd p.baseFees (gross - net)
  let changed : Leg := ⟨p.base + net, p.quote - direct, fees, p.quoteFees⟩
  let post := pick isSpot changed z
  let first := pick isSpot a changed
  let book : Book := ⟨post.base, post.quote, first.base, first.quote, b.base, b.quote⟩
  let q := search book isSpot (direct / 100) 0 0 100
  -- Keep the intermediate choice scalar for the checked IR replay.
  let l := routeSpot post first b q direct
  let r := routeConditional post first b q direct
  let t : Trade := ⟨⟨pick isSpot l.pools.spot r.pools.spot,
                      pick isSpot l.pools.pass r.pools.pass,
                      pick isSpot l.pools.fail r.pools.fail⟩, selectWord isSpot l.out r.out⟩
  Scalar.require (t.out >= minimum) Err.invalidArgument
  let x := t.pools.spot
  let y := t.pools.pass
  let w := t.pools.fail
  Scalar.require (productOK z.base z.quote x.base x.quote) Err.invalidArgument
  Scalar.require (productOK a.base a.quote y.base y.quote) Err.invalidArgument
  Scalar.require (productOK b.base b.quote w.base w.quote) Err.invalidArgument
  conserve z a x y gross t.out
  conserve z b x w (selectWord isSpot gross 0) (selectWord isSpot t.out 0)
  return ⟨⟨orient buy x, orient buy (pick isFail w y), orient buy (pick isFail y w)⟩, t.out⟩

end Percolator.Futarchy.Live
