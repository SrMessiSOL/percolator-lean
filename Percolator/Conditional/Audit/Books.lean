import Percolator.Conditional.Audit.Post

/-! # Opening, sealing and combining a pair of conditional books

The caller chooses no prices and supplies no amounts. Each arithmetic
witness below is a word whose value is prescribed in natural numbers.
The books belong to the session and the session names the terms.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Books
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Batches

svm_call Start accounts Batches.Open entry Percolator.Conditional.dispatch opcode 15
  records decision : Session, terms : Terms, yes : Book, no : Book
svm_call SealCall accounts Batches.Seal entry Percolator.Conditional.dispatch opcode 17
  records book : Book, decision : Session, terms : Terms
svm_call Combine accounts Batches.Pair entry Percolator.Conditional.dispatch opcode 18
  records decision : Session, terms : Terms, yes : Book, no : Book

/-! ### Op 15. Make the next pair before the end of its window. -/

def Start.Accounts (d : Start) : Prop :=
  (d.decision.writable ∧ IsRecord d.decision.old d.pid Session.size Session.marker) ∧
  IsRecord d.terms.old d.pid Terms.size Terms.marker ∧
  (d.yes.writable ∧ IsRecord d.yes.old d.pid Book.size Prepared.marker) ∧
  (d.no.writable ∧ IsRecord d.no.old d.pid Book.size Prepared.marker) ∧ d.operator.signed

def Start.yesPrep (d : Start) := Prepared.readBytes d.yes.old.data
def Start.noPrep (d : Start) := Prepared.readBytes d.no.old.data

def Start.Ready (d : Start) : Prop :=
  d.ix.size = 1 ∧ d.decision.before.terms = d.terms.key ∧ d.decision.before.outcome = 0 ∧
  d.yesPrep.operator = d.operator.key ∧ d.noPrep.operator = d.operator.key

def Start.schedule (d : Start) : Schedule :=
  ⟨d.decision.key, d.decision.before.first, d.decision.before.endSlot,
    d.decision.before.created, d.terms.before.batches, d.terms.before.interval,
    d.yesPrep.payer, d.noPrep.payer⟩

def NextWindow (v : Schedule) (slot : UInt64) (w : Window) : Prop :=
  (v.created < v.batches ∧ 0 < v.interval) ∧
  ∃ serial : UInt64, serial.toNat = v.created.toNat + 1 ∧
  ∃ offset : UInt64, offset.toNat = v.created.toNat * v.interval.toNat ∧
  ∃ first : UInt64, first.toNat = v.first.toNat + offset.toNat ∧
  ∃ last : UInt64, last.toNat = first.toNat + v.interval.toNat ∧
  (last ≤ v.deadline ∧ slot < last) ∧ (⟨serial, first, last⟩ : Window) = w

def Start.Allowed (d : Start) : Prop :=
  d.metas.length = 5 ∧ d.Distinct ∧ d.Accounts ∧ d.Ready ∧
  ∃ w, NextWindow d.schedule d.c.slot w

def blank (session : Pubkey) (w : Window) (world : UInt64) (payer : Pubkey) : Book :=
  { decision := session, batch := w.batch, world := world, first := w.first, endSlot := w.endSlot,
    totalBid := 0, totalAsk := 0, closed := 0, tick := 0, price := 0, volume := 0, burn := 0, spent := 0,
    bid0 := 0, bid1 := 0, bid2 := 0, bid3 := 0, bid4 := 0, bid5 := 0, bid6 := 0, bid7 := 0,
    ask0 := 0, ask1 := 0, ask2 := 0, ask3 := 0, ask4 := 0, ask5 := 0, ask6 := 0, ask7 := 0,
    payer := payer }

def Start.OnlyIf : Prop := Start.ExactlyThisManyAccounts ∧ ∀ d : Start, d.ok → d.Allowed
def Start.Works : Prop := ∀ d : Start, d.Allowed → d.ok
def Start.Effect : Prop := ∀ d : Start, d.ok →
  d.calls = [] ∧ d.OnlyChanges [d.decision.key, d.yes.key, d.no.key] ∧
  d.decision.OnlyDataChanges ∧ d.yes.OnlyDataChanges ∧ d.no.OnlyDataChanges ∧
  ∃ w, NextWindow d.schedule d.c.slot w ∧
    d.decision.after = { d.decision.before with created := w.batch } ∧
    d.yes.after = blank d.decision.key w 0 d.yesPrep.payer ∧
    d.no.after = blank d.decision.key w 1 d.noPrep.payer ∧
    IsRecord d.yes.new d.pid Book.size Book.marker ∧ IsRecord d.no.new d.pid Book.size Book.marker

/-! ### Op 17. Users set the tick. Reward takes only residual offers. -/

def SealCall.Accounts (d : SealCall) : Prop :=
  (d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker) ∧
  IsRecord d.decision.old d.pid Session.size Session.marker ∧
  IsRecord d.terms.old d.pid Terms.size Terms.marker

def SealCall.Ready (d : SealCall) : Prop :=
  d.ix.size = 1 ∧ d.decision.before.terms = d.terms.key ∧ d.decision.before.outcome = 0 ∧
  d.book.before.decision = d.decision.key ∧ d.book.before.closed = 0

def SealCall.contents (d : SealCall) : SealView :=
  ⟨Post.depth d.book.before, d.book.before.endSlot, d.terms.before.low, d.terms.before.step,
    d.terms.before.depth, d.decision.before.budget, d.terms.before.batches, d.decision.before.virtual⟩

def AtClose (v : SealView) (slot : UInt64) (r : Sealed) : Prop :=
  let pot := v.budget / v.batches
  let best := clear v.depth
  (v.deadline ≤ slot ∧ 0 < v.minimum) ∧ (0 < v.batches ∧ v.batches ≤ v.budget) ∧
  pot * v.batches = v.budget ∧
  ∃ delta : UInt64, delta.toNat = best.tick.toNat * v.step.toNat ∧
  ∃ price : UInt64, price.toNat = v.low.toNat + delta.toNat ∧ 0 < price ∧
  ∃ residual : UInt64, residual.toNat + best.volume.toNat = best.supply.toNat ∧
  ∃ available : UInt64, available.toNat = (pot / price).toNat - v.reserve.toNat ∧
  ∃ lots : UInt64, lots.toNat = Nat.min residual.toNat available.toNat ∧
  let burn := Depth.pick (best.volume >= v.minimum) lots 0
  ∃ spent : UInt64, spent.toNat = burn.toNat * price.toNat ∧
    (⟨best.tick, price, best.volume, burn, spent⟩ : Sealed) = r

def SealCall.Allowed (d : SealCall) : Prop :=
  d.metas.length = 3 ∧ d.Distinct ∧ d.Accounts ∧ d.Ready ∧
  ∃ r, AtClose d.contents d.c.slot r

def sealedBook (b : Book) (r : Sealed) : Book :=
  { b with closed := 1, tick := r.tick, price := r.price, volume := r.volume, burn := r.burn, spent := r.spent }

def SealCall.OnlyIf : Prop := SealCall.ExactlyThisManyAccounts ∧ ∀ d : SealCall, d.ok → d.Allowed
def SealCall.Works : Prop := ∀ d : SealCall, d.Allowed → d.ok
def SealCall.Effect : Prop := ∀ d : SealCall, d.ok →
  d.calls = [] ∧ d.OnlyChanges [d.book.key] ∧ d.book.OnlyDataChanges ∧
  ∃ r, AtClose d.contents d.c.slot r ∧ d.book.after = sealedBook d.book.before r ∧
    r.spent.toNat ≤ d.contents.budget.toNat / d.contents.batches.toNat ∧
    r.volume.toNat + r.burn.toNat ≤ (clear d.contents.depth).supply.toNat ∧
    (r.volume < d.contents.minimum → r.burn = 0)

/-! ### Op 18. Consume both observations in order and respect each cap. -/

def Combine.Accounts (d : Combine) : Prop :=
  (d.decision.writable ∧ IsRecord d.decision.old d.pid Session.size Session.marker) ∧
  IsRecord d.terms.old d.pid Terms.size Terms.marker ∧
  IsRecord d.yes.old d.pid Book.size Book.marker ∧ IsRecord d.no.old d.pid Book.size Book.marker

def Combine.Ready (d : Combine) : Prop :=
  d.ix.size = 1 ∧ d.decision.before.terms = d.terms.key ∧ d.decision.before.outcome = 0 ∧
  d.yes.before.decision = d.decision.key ∧ d.yes.before.closed = 1 ∧ d.yes.before.world = 0 ∧
  d.no.before.decision = d.decision.key ∧ d.no.before.closed = 1 ∧ d.no.before.world = 1

def seen (b : Book) : Observation := ⟨b.first, b.endSlot, b.batch, b.price, b.volume, b.spent, b.burn⟩

def totals (s : Session) : Totals :=
  ⟨⟨s.passLo, s.passHi⟩, ⟨s.failLo, s.failHi⟩, s.passSpent, s.failSpent,
    s.passBurn, s.failBurn, s.gap, s.combined⟩

def Combine.pair (d : Combine) : CombineView :=
  ⟨totals d.decision.before, seen d.yes.before, seen d.no.before, d.terms.before.batches,
    d.terms.before.interval, d.terms.before.lot, d.terms.before.depth, d.decision.before.budget⟩

def NextPair (v : CombineView) (slot : UInt64) (r : Totals) : Prop :=
  let a := v.prev
  let p := v.passBook
  let f := v.failBook
  ∃ n : UInt64, n.toNat = a.combined.toNat + 1 ∧
  ((n ≤ v.batches ∧ p.batch = n) ∧ f.batch = n) ∧
  ((p.first = f.first ∧ p.endSlot = f.endSlot) ∧ p.endSlot ≤ slot) ∧
  ∃ elapsed : UInt64, elapsed.toNat + p.first.toNat = p.endSlot.toNat ∧
  (elapsed = v.interval ∧ 0 < v.interval) ∧
  ∃ paidPass : UInt64, paidPass.toNat = a.passSpent.toNat + p.spent.toNat ∧
  ∃ paidFail : UInt64, paidFail.toNat = a.failSpent.toNat + f.spent.toNat ∧
  (paidPass ≤ v.budget ∧ paidFail ≤ v.budget) ∧
  ∃ passAtoms : UInt64, passAtoms.toNat = p.burn.toNat * v.lot.toNat ∧
  ∃ failAtoms : UInt64, failAtoms.toNat = f.burn.toNat * v.lot.toNat ∧
  ∃ passBurn : UInt64, passBurn.toNat = a.passBurn.toNat + passAtoms.toNat ∧
  ∃ failBurn : UInt64, failBurn.toNat = a.failBurn.toNat + failAtoms.toNat ∧
  (⟨accumulate a.passSum p.price v.interval, accumulate a.failSum f.price v.interval,
    paidPass, paidFail, passBurn, failBurn,
    Depth.pick (p.volume < v.minimum || f.volume < v.minimum) 1 a.gap, n⟩ : Totals) = r

def Combine.Allowed (d : Combine) : Prop :=
  d.metas.length = 4 ∧ d.Distinct ∧ d.Accounts ∧ d.Ready ∧
  ∃ r, NextPair d.pair d.c.slot r

def applied (s : Session) (r : Totals) : Session :=
  { s with combined := r.combined, gap := r.gap, passLo := r.passSum.lo, passHi := r.passSum.hi,
           failLo := r.failSum.lo, failHi := r.failSum.hi, passSpent := r.passSpent,
           failSpent := r.failSpent, passBurn := r.passBurn, failBurn := r.failBurn }

def Combine.OnlyIf : Prop := Combine.ExactlyThisManyAccounts ∧ ∀ d : Combine, d.ok → d.Allowed
def Combine.Works : Prop := ∀ d : Combine, d.Allowed → d.ok
def Combine.Effect : Prop := ∀ d : Combine, d.ok →
  d.calls = [] ∧ d.OnlyChanges [d.decision.key] ∧ d.decision.OnlyDataChanges ∧
  ∃ r, NextPair d.pair d.c.slot r ∧ d.decision.after = applied d.decision.before r ∧
    r.combined.toNat = d.decision.before.combined.toNat + 1 ∧
    r.passSpent ≤ d.decision.before.budget ∧ r.failSpent ≤ d.decision.before.budget ∧
    r.passBurn.toNat = d.decision.before.passBurn.toNat + d.yes.before.burn.toNat * d.terms.before.lot.toNat ∧
    r.failBurn.toNat = d.decision.before.failBurn.toNat + d.no.before.burn.toNat * d.terms.before.lot.toNat

def Promises : Prop :=
  (Start.OnlyIf ∧ Start.Works ∧ Start.Effect) ∧
  (SealCall.OnlyIf ∧ SealCall.Works ∧ SealCall.Effect) ∧
  (Combine.OnlyIf ∧ Combine.Works ∧ Combine.Effect)

end Percolator.Conditional.Audit.Books
