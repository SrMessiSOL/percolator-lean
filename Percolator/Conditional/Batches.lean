import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslArith
import Percolator.Conditional.Book
import Percolator.Conditional.Math

/-!
# Batch creation, peer clearing and slot-weighted evidence

A pair has one serial number and one observation window. Only these
handlers create, seal and combine it. Anyone may advance the sequence.
No instruction supplies the winning price or a filled quantity.
-/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite

namespace Batches

abbrev invalid := Err.invalidAccountData

@[inline] def live {n : Nat} (decision terms : Fin n) : Query (Fin n) 1 Unit := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check (← same (Session.q.terms decision) (.account terms)) invalid
  check ((← Session.q.outcome decision) == 0) invalid

accounts Pair := decision, terms, yes, no

structure Schedule where
  key : Pubkey
  first : UInt64
  deadline : UInt64
  created : UInt64
  batches : UInt64
  interval : UInt64

structure Window where
  batch : UInt64
  first : UInt64
  endSlot : UInt64

@[inline] def emptyBook (key : Pubkey) (w : Window) (side : UInt64) : Writes :=
  Book.init
    { decision := key, batch := w.batch, world := side, first := w.first, endSlot := w.endSlot,
      totalBid := 0, totalAsk := 0, closed := 0, tick := 0, price := 0, volume := 0, burn := 0, spent := 0,
      bid0 := 0, bid1 := 0, bid2 := 0, bid3 := 0, bid4 := 0, bid5 := 0, bid6 := 0, bid7 := 0,
      ask0 := 0, ask1 := 0, ask2 := 0, ask3 := 0, ask4 := 0, ask5 := 0, ask6 := 0, ask7 := 0 }

open Pair in
@[inline] def openHandler (_ : UInt64) : Handler 3 (Fin count) 1 Schedule Window where
  targets := vec3 decision yes no
  specs := [(decision, Session.account { writable := true }), (terms, Terms.account {}),
    (yes, unused Book.size), (no, unused Book.size)]
  distinct := [(decision, yes), (decision, no), (yes, no)]
  errAlias := Err.invalidArgument
  read := do
    live decision terms
    return ⟨← readKey decision, ← Session.q.first decision, ← Session.q.endSlot decision,
      ← Session.q.created decision, ← Terms.q.batches terms, ← Terms.q.interval terms⟩
  compute := fun v slot => do
    Scalar.require (v.created < v.batches && v.interval > 0) invalid
    let serial ← Scalar.add v.created 1
    let offset ← Scalar.mulDiv v.created v.interval 1
    let first ← Scalar.add v.first offset
    let last ← Scalar.add first v.interval
    Scalar.require (last <= v.deadline && slot < last) invalid
    return ⟨serial, first, last⟩
  fields := vec3
    (fun _ _ w => Session.set [.created w.batch])
    (fun v _ w => emptyBook v.key w 0)
    (fun v _ w => emptyBook v.key w 1)
  event := fun _ _ w => ⟨15, w.batch, w.first, w.endSlot, 0⟩

accounts Seal := book, decision, terms

structure SealView where
  depth : Depth
  deadline : UInt64
  low : UInt64
  step : UInt64
  minimum : UInt64
  budget : UInt64
  batches : UInt64
  reserve : UInt64

structure Sealed where
  tick : UInt64
  price : UInt64
  volume : UInt64
  burn : UInt64
  spent : UInt64

/-- All participants cross at a common price. Only the remaining
    supply can be bought by Reward and only after a sufficient cross.
    The decision carries a reserve quantity in lots per batch. -/
@[inline] def sealPlan (v : SealView) (slot : UInt64) : Scalar Sealed := do
  Scalar.require (v.deadline <= slot && v.minimum > 0) invalid
  Scalar.require (v.batches > 0 && v.budget >= v.batches) invalid
  let pot := v.budget / v.batches
  Scalar.require (pot * v.batches == v.budget) invalid
  let best := clear v.depth
  let delta ← Scalar.mulDiv best.tick v.step 1
  let price ← Scalar.add v.low delta
  Scalar.require (price > 0) invalid
  let residual ← Scalar.sub best.supply best.volume
  let available ← DslArith.satSub (pot / price) v.reserve
  let lots ← Scalar.min residual available
  let burn := Depth.pick (best.volume >= v.minimum) lots 0
  let spent ← Scalar.mulDiv burn price 1
  return ⟨best.tick, price, best.volume, burn, spent⟩

open Seal in
@[inline] def sealHandler (_ : UInt64) : Handler 1 (Fin count) 1 SealView Sealed where
  targets := fun _ => book
  specs := [(book, Book.account { writable := true }), (decision, Session.account {}), (terms, Terms.account {})]
  errAlias := Err.invalidArgument
  read := do
    live decision terms
    check (← same (Book.q.decision book) (.account decision)) invalid
    check ((← Book.q.closed book) == 0) invalid
    return ⟨← readDepth book, ← Book.q.endSlot book, ← Terms.q.low terms, ← Terms.q.step terms,
      ← Terms.q.depth terms, ← Session.q.budget decision, ← Terms.q.batches terms, ← Session.q.virtual decision⟩
  compute := sealPlan
  fields := fun _ _ _ t => Book.set [.closed 1, .tick t.tick, .price t.price, .volume t.volume,
    .burn t.burn, .spent t.spent]
  event := fun _ _ t => ⟨17, t.price, t.volume, t.burn, t.spent⟩

structure Totals where
  passSum : Wide
  failSum : Wide
  passSpent : UInt64
  failSpent : UInt64
  passBurn : UInt64
  failBurn : UInt64
  gap : UInt64
  combined : UInt64

structure Observation where
  first : UInt64
  endSlot : UInt64
  batch : UInt64
  price : UInt64
  volume : UInt64
  spent : UInt64
  burn : UInt64

structure CombineView where
  prev : Totals
  passBook : Observation
  failBook : Observation
  batches : UInt64
  interval : UInt64
  lot : UInt64
  minimum : UInt64
  budget : UInt64

open Pair in
@[inline] def observation (b : Fin count) (world : UInt64) : Query (Fin count) 1 Observation := do
  check (← same (Book.q.decision b) (.account decision)) invalid
  check ((← Book.q.closed b) == 1) invalid
  check ((← Book.q.world b) == world) invalid
  return ⟨← Book.q.first b, ← Book.q.endSlot b, ← Book.q.batch b, ← Book.q.price b,
    ← Book.q.volume b, ← Book.q.spent b, ← Book.q.burn b⟩

/-- Consume an entire sealed pair in sequence. The gap is sticky and
    each outcome is charged independently against the same fixed cap. -/
@[inline] def combinePlan (v : CombineView) (slot : UInt64) : Scalar Totals := do
  let a := v.prev
  let p := v.passBook
  let f := v.failBook
  let n ← Scalar.add a.combined 1
  Scalar.require (n <= v.batches && p.batch == n && f.batch == n) invalid
  Scalar.require (p.first == f.first && p.endSlot == f.endSlot && p.endSlot <= slot) invalid
  let elapsed ← Scalar.sub p.endSlot p.first
  Scalar.require (elapsed == v.interval && v.interval > 0) invalid
  let paidPass ← Scalar.add a.passSpent p.spent
  let paidFail ← Scalar.add a.failSpent f.spent
  Scalar.require (paidPass <= v.budget && paidFail <= v.budget) invalid
  let passAtoms ← Scalar.mulDiv p.burn v.lot 1
  let failAtoms ← Scalar.mulDiv f.burn v.lot 1
  let passBurn ← Scalar.add a.passBurn passAtoms
  let failBurn ← Scalar.add a.failBurn failAtoms
  let gap := Depth.pick (p.volume < v.minimum || f.volume < v.minimum) 1 a.gap
  return ⟨accumulate a.passSum p.price v.interval, accumulate a.failSum f.price v.interval,
    paidPass, paidFail, passBurn, failBurn, gap, n⟩

open Pair in
@[inline] def combineHandler (_ : UInt64) : Handler 1 (Fin count) 1 CombineView Totals where
  targets := fun _ => decision
  specs := [(decision, Session.account { writable := true }), (terms, Terms.account {}),
    (yes, Book.account {}), (no, Book.account {})]
  distinct := [(yes, no)]
  errAlias := Err.invalidArgument
  read := do
    live decision terms
    let a : Totals := ⟨⟨← Session.q.passLo decision, ← Session.q.passHi decision⟩,
      ⟨← Session.q.failLo decision, ← Session.q.failHi decision⟩,
      ← Session.q.passSpent decision, ← Session.q.failSpent decision,
      ← Session.q.passBurn decision, ← Session.q.failBurn decision,
      ← Session.q.gap decision, ← Session.q.combined decision⟩
    return ⟨a, ← observation yes 0, ← observation no 1, ← Terms.q.batches terms, ← Terms.q.interval terms,
      ← Terms.q.lot terms, ← Terms.q.depth terms, ← Session.q.budget decision⟩
  compute := combinePlan
  fields := fun _ _ _ t => Session.set [.combined t.combined, .gap t.gap,
    .passLo t.passSum.lo, .passHi t.passSum.hi, .failLo t.failSum.lo, .failHi t.failSum.hi,
    .passSpent t.passSpent, .failSpent t.failSpent, .passBurn t.passBurn, .failBurn t.failBurn]
  event := fun _ _ t => ⟨18, t.combined, t.gap, t.passSpent, t.failSpent⟩

end Batches

set_option maxHeartbeats 1200000 in
def openBooks (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Pair.count
    (fun i => Handler.entry Batches.openHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

set_option maxHeartbeats 1200000 in
def sealBook (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Seal.count
    (fun i => Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

set_option maxHeartbeats 1200000 in
def combineBooks (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Pair.count
    (fun i => Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

end Percolator.Conditional
