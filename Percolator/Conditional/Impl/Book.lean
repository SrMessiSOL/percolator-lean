import Percolator.Conditional.Impl.Layout

/-!
# One conditional peer book

Levels are indexed from zero in increasing price order. The submission
handler checks the index and the new total on the selected side before
committing a depth change. Thus each partial sum below fits one word.
All offsets are static. Only the eight bids and eight asks are updated.
-/
set_option autoImplicit false

namespace Percolator.Conditional
open LeanSVM LeanSVM.Verify

structure Depth where
  bid0 : UInt64
  bid1 : UInt64
  bid2 : UInt64
  bid3 : UInt64
  bid4 : UInt64
  bid5 : UInt64
  bid6 : UInt64
  bid7 : UInt64
  ask0 : UInt64
  ask1 : UInt64
  ask2 : UInt64
  ask3 : UInt64
  ask4 : UInt64
  ask5 : UInt64
  ask6 : UInt64
  ask7 : UInt64

@[inline] def readDepth {n l : Nat} (b : Fin n) : Query (Fin n) l Depth := do
  return ⟨← Book.q.bid0 b, ← Book.q.bid1 b, ← Book.q.bid2 b, ← Book.q.bid3 b,
          ← Book.q.bid4 b, ← Book.q.bid5 b, ← Book.q.bid6 b, ← Book.q.bid7 b,
          ← Book.q.ask0 b, ← Book.q.ask1 b, ← Book.q.ask2 b, ← Book.q.ask3 b,
          ← Book.q.ask4 b, ← Book.q.ask5 b, ← Book.q.ask6 b, ← Book.q.ask7 b⟩

structure Clearing where
  tick : UInt64
  volume : UInt64
  supply : UInt64

namespace Depth

@[noinline] def pick (b : Bool) (yes no : UInt64) : UInt64 := if b then yes else no

@[noinline] def four (i a b c d : UInt64) : UInt64 :=
  if i == 0 then a else if i == 1 then b else if i == 2 then c else d

@[noinline] def increase (old index level amount : UInt64) : UInt64 :=
  if index == level then old + amount else old

@[noinline] def betterLots (buy : Bool) (index level bids asks : UInt64) : UInt64 :=
  if buy then (if index < level then bids else 0)
  else (if level < index then asks else 0)

@[noinline] def cross (demand supply : UInt64) : UInt64 :=
  if demand < supply then demand else supply

/-- Visit ticks from low to high. Only a strict increase replaces the
    leader, so a plateau retains its first price and its own supply. -/
@[inline] def visit (prev : Clearing) (tick demand supply : UInt64) : Clearing :=
  let volume := cross demand supply
  let improves : Bool := prev.volume < volume
  ⟨pick improves tick prev.tick, pick improves volume prev.volume,
   pick improves supply prev.supply⟩

end Depth

/-- Same-price priority is fixed by this quantity before submission. -/
@[inline] def bucket (d : Depth) (buy : Bool) (index : UInt64) : UInt64 :=
  let i := index &&& 3
  let bids := Depth.pick (index < 4)
    (Depth.four i d.bid0 d.bid1 d.bid2 d.bid3) (Depth.four i d.bid4 d.bid5 d.bid6 d.bid7)
  let asks := Depth.pick (index < 4)
    (Depth.four i d.ask0 d.ask1 d.ask2 d.ask3) (Depth.four i d.ask4 d.ask5 d.ask6 d.ask7)
  Depth.pick buy bids asks

@[inline] def addWrites (d : Depth) (buy : Bool) (index amount : UInt64) : Writes :=
  let b := Depth.pick buy amount 0
  let a := Depth.pick buy 0 amount
  Book.set [
    .bid0 (Depth.increase d.bid0 index 0 b), .bid1 (Depth.increase d.bid1 index 1 b),
    .bid2 (Depth.increase d.bid2 index 2 b), .bid3 (Depth.increase d.bid3 index 3 b),
    .bid4 (Depth.increase d.bid4 index 4 b), .bid5 (Depth.increase d.bid5 index 5 b),
    .bid6 (Depth.increase d.bid6 index 6 b), .bid7 (Depth.increase d.bid7 index 7 b),
    .ask0 (Depth.increase d.ask0 index 0 a), .ask1 (Depth.increase d.ask1 index 1 a),
    .ask2 (Depth.increase d.ask2 index 2 a), .ask3 (Depth.increase d.ask3 index 3 a),
    .ask4 (Depth.increase d.ask4 index 4 a), .ask5 (Depth.increase d.ask5 index 5 a),
    .ask6 (Depth.increase d.ask6 index 6 a), .ask7 (Depth.increase d.ask7 index 7 a)]

/-- Strictly better orders precede the same-price quantity saved by
    the receipt. Evaluate against final depth, even for a late arrival. -/
@[inline] def ahead (d : Depth) (buy : Bool) (index : UInt64) : UInt64 :=
  Depth.betterLots buy index 0 d.bid0 d.ask0 + Depth.betterLots buy index 1 d.bid1 d.ask1 +
  Depth.betterLots buy index 2 d.bid2 d.ask2 + Depth.betterLots buy index 3 d.bid3 d.ask3 +
  Depth.betterLots buy index 4 d.bid4 d.ask4 + Depth.betterLots buy index 5 d.bid5 d.ask5 +
  Depth.betterLots buy index 6 d.bid6 d.ask6 + Depth.betterLots buy index 7 d.bid7 d.ask7

/-- Scan cumulative bid and ask quantities in opposite directions.
    The caller requires a positive minimum peer volume before using the
    result. Reward only sees residual supply at the chosen tick. -/
@[inline] def clear (d : Depth) : Clearing :=
  let b6 := d.bid7 + d.bid6
  let b5 := b6 + d.bid5
  let b4 := b5 + d.bid4
  let b3 := b4 + d.bid3
  let b2 := b3 + d.bid2
  let b1 := b2 + d.bid1
  let b0 := b1 + d.bid0
  let a1 := d.ask0 + d.ask1
  let a2 := a1 + d.ask2
  let a3 := a2 + d.ask3
  let a4 := a3 + d.ask4
  let a5 := a4 + d.ask5
  let a6 := a5 + d.ask6
  let a7 := a6 + d.ask7
  let c0 : Clearing := ⟨0, Depth.cross b0 d.ask0, d.ask0⟩
  let c1 := Depth.visit c0 1 b1 a1
  let c2 := Depth.visit c1 2 b2 a2
  let c3 := Depth.visit c2 3 b3 a3
  let c4 := Depth.visit c3 4 b4 a4
  let c5 := Depth.visit c4 5 b5 a5
  let c6 := Depth.visit c5 6 b6 a6
  Depth.visit c6 7 d.bid7 a7

end Percolator.Conditional
