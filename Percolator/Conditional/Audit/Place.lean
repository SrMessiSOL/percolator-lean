import LeanSVM.Verify.PromiseSyntax
import Percolator.Conditional.Program

/-!
# Conditional Reward, instruction 16

A trader signs for a new order in one book. The two worlds share a
deposit. Each must be funded after reserving the fees of both worlds.
The new ticket remembers the earlier quantity at the same price.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Place
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

svm_call Call accounts Orders.Place entry Percolator.Conditional.dispatch opcode 16
  records book : Book, position : Position, ticket : Ticket, decision : Session, terms : Terms

variable (d : Call)

def Call.Accounts : Prop :=
  (d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker) ∧
  (d.position.writable ∧ IsRecord d.position.old d.pid Position.size Position.marker) ∧
  (d.ticket.writable ∧ IsRecord d.ticket.old d.pid Ticket.size Prepared.marker) ∧
  IsRecord d.decision.old d.pid Session.size Session.marker ∧
  IsRecord d.terms.old d.pid Terms.size Terms.marker ∧ d.user.signed

def Call.OpenBook : Prop :=
  d.ix.size = 25 ∧ d.position.before.decision = d.decision.key ∧
  d.position.before.user = d.user.key ∧
  (Prepared.readBytes d.ticket.old.data).operator = d.user.key ∧ d.book.before.decision = d.decision.key ∧
  d.decision.before.terms = d.terms.key ∧ d.decision.before.outcome = 0 ∧ d.book.before.closed = 0

/-- Read the old records and the signed side, price index and lot count. -/
def Call.order : Orders.Submission :=
  let b := d.book.before
  let p := d.position.before
  let t := d.terms.before
  ⟨d.book.key, d.position.key,
    ⟨b.bid0, b.bid1, b.bid2, b.bid3, b.bid4, b.bid5, b.bid6, b.bid7,
      b.ask0, b.ask1, b.ask2, b.ask3, b.ask4, b.ask5, b.ask6, b.ask7⟩,
    ⟨p.cash, p.stock, p.yesCash, p.noCash, p.yesCoin, p.noCoin, p.fees, p.pending,
      p.yesBatch, p.noBatch, p.yesSide, p.noSide⟩,
    b.totalBid, b.totalAsk, b.world, b.batch, b.first, b.endSlot, t.low, t.step, t.lot, t.feeRate,
    byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9, byteArrayReadU64 d.ix 17, (Prepared.readBytes d.ticket.old.data).payer⟩

/-- Each intermediate amount must fit the SDK's checked arithmetic. A buyer
    reserves at its limit. A seller may clear at the highest price. -/
def Funded (v : Orders.Submission) : Prop :=
  let yes := v.world == 0
  let buy := v.buy == 1
  let l := v.locks
  ∃ bids, (Scalar.add v.totalBid (Depth.pick buy v.lots 0)).eval = .ok bids ∧
  ∃ asks, (Scalar.add v.totalAsk (Depth.pick buy 0 v.lots)).eval = .ok asks ∧
  ∃ distance, (Scalar.mulDiv v.step (Depth.pick buy v.tick 7) 1).eval = .ok distance ∧
  ∃ price, (Scalar.add v.low distance).eval = .ok price ∧
  ∃ amount, (Scalar.mulDiv v.lots price 1).eval = .ok amount ∧
  ∃ hold, (Orders.charge amount v.rate).eval = .ok hold ∧
  ∃ fees, (Scalar.add l.fees hold).eval = .ok fees ∧
  ∃ quote, (Scalar.add (Depth.pick yes l.yesCash l.noCash) (Depth.pick buy amount 0)).eval = .ok quote ∧
  ∃ size, (Scalar.mulDiv (Depth.pick buy 0 v.lots) v.lot 1).eval = .ok size ∧
  ∃ coins, (Scalar.add (Depth.pick yes l.yesCoin l.noCoin) size).eval = .ok coins ∧
  ∃ free, (Scalar.sub l.cash fees).eval = .ok free ∧
    (quote ≤ free ∧ Depth.pick yes l.noCash l.yesCash ≤ free) ∧
    (coins ≤ l.stock ∧ Depth.pick yes l.noCoin l.yesCoin ≤ l.stock) ∧
    ∃ pending, (Scalar.add l.pending 1).eval = .ok pending

/-- Within a batch, a position may trade on only one side of this book. -/
def Admissible (v : Orders.Submission) (slot : UInt64) : Prop :=
  let yes := v.world == 0
  let previous := Depth.pick yes v.locks.yesBatch v.locks.noBatch
  let side := Depth.pick yes v.locks.yesSide v.locks.noSide
  (v.first ≤ slot ∧ slot < v.endSlot) ∧ ((v.buy ≤ 1 ∧ v.tick < 8) ∧ 0 < v.lots) ∧
  (v.world ≤ 1 ∧ 0 < v.batch) ∧
  (previous < v.batch ∨ previous = v.batch ∧ side = v.buy) ∧ Funded v

def Call.Allowed : Prop :=
  d.metas.length = 6 ∧ d.Distinct ∧ d.Accounts ∧ d.OpenBook ∧ Admissible d.order d.c.slot

def OnlyIf : Prop := Call.ExactlyThisManyAccounts ∧ ∀ d : Call, d.ok → d.Allowed

def Works : Prop := ∀ d : Call, d.Allowed → d.ok

/-- The matching side gains lots at the chosen price only. -/
def afterBook (old : Book) (v : Orders.Submission) (r : Orders.Reservation) : Book :=
  let b := Depth.pick (v.buy == 1) v.lots 0
  let a := Depth.pick (v.buy == 1) 0 v.lots
  { old with totalBid := r.totalBid, totalAsk := r.totalAsk
             bid0 := Depth.increase old.bid0 v.tick 0 b
             bid1 := Depth.increase old.bid1 v.tick 1 b
             bid2 := Depth.increase old.bid2 v.tick 2 b
             bid3 := Depth.increase old.bid3 v.tick 3 b
             bid4 := Depth.increase old.bid4 v.tick 4 b
             bid5 := Depth.increase old.bid5 v.tick 5 b
             bid6 := Depth.increase old.bid6 v.tick 6 b
             bid7 := Depth.increase old.bid7 v.tick 7 b
             ask0 := Depth.increase old.ask0 v.tick 0 a
             ask1 := Depth.increase old.ask1 v.tick 1 a
             ask2 := Depth.increase old.ask2 v.tick 2 a
             ask3 := Depth.increase old.ask3 v.tick 3 a
             ask4 := Depth.increase old.ask4 v.tick 4 a
             ask5 := Depth.increase old.ask5 v.tick 5 a
             ask6 := Depth.increase old.ask6 v.tick 6 a
             ask7 := Depth.increase old.ask7 v.tick 7 a }

def afterPosition (old : Position) (v : Orders.Submission) (r : Orders.Reservation) : Position :=
  let yes := v.world == 0
  { old with
    yesCash := Depth.pick yes r.quote old.yesCash, noCash := Depth.pick yes old.noCash r.quote
    yesCoin := Depth.pick yes r.coins old.yesCoin, noCoin := Depth.pick yes old.noCoin r.coins
    fees := r.fees, pending := r.pending
    yesBatch := Depth.pick yes v.batch old.yesBatch, noBatch := Depth.pick yes old.noBatch v.batch
    yesSide := Depth.pick yes v.buy old.yesSide, noSide := Depth.pick yes old.noSide v.buy }

/-- All totals below use unbounded integers. The hold rounds the full
    notional upwards, even if only part of the order eventually fills. -/
def Amounts (v : Orders.Submission) (r : Orders.Reservation) : Prop :=
  let buy := v.buy == 1
  let yes := v.world == 0
  let amount := v.lots.toNat * (v.low.toNat + v.step.toNat * (Depth.pick buy v.tick 7).toNat)
  r.totalBid.toNat = v.totalBid.toNat + (Depth.pick buy v.lots 0).toNat ∧
  r.totalAsk.toNat = v.totalAsk.toNat + (Depth.pick buy 0 v.lots).toNat ∧
  r.quote.toNat = (Depth.pick yes v.locks.yesCash v.locks.noCash).toNat +
    (if buy then amount else 0) ∧
  r.coins.toNat = (Depth.pick yes v.locks.yesCoin v.locks.noCoin).toNat +
    (Depth.pick buy 0 v.lots).toNat * v.lot.toNat ∧
  r.fees.toNat = v.locks.fees.toNat + (amount * v.rate.toNat + 999999) / 1000000 ∧
  r.pending.toNat = v.locks.pending.toNat + 1 ∧
  r.prior = bucket v.depth buy v.tick

def Effect : Prop := ∀ d : Call, d.ok →
  d.calls = [] ∧ d.OnlyChanges [d.book.key, d.position.key, d.ticket.key] ∧
  d.book.OnlyDataChanges ∧ d.position.OnlyDataChanges ∧ d.ticket.OnlyDataChanges ∧
  ∃ r, Amounts d.order r ∧ d.book.after = afterBook d.book.before d.order r ∧
    d.position.after = afterPosition d.position.before d.order r ∧
    d.ticket.after =
      { book := d.book.key, position := d.position.key, buy := d.order.buy,
        tick := d.order.tick, lots := d.order.lots, prior := r.prior, done := 0, payer := d.order.payer }

def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.Place
