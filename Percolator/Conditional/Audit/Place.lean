import Percolator.Conditional.Audit.Post

/-!
# Conditional Reward, instruction 16

A trader signs for a new order in one book. The two worlds share a
deposit. Each must be funded after reserving the fees of both worlds.
The new ticket remembers the earlier quantity at the same price.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Place
open LeanSVM LeanSVM.Verify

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
  ⟨d.book.key, d.position.key, Post.depth b,
    ⟨p.cash, p.stock, p.yesCash, p.noCash, p.yesCoin, p.noCoin, p.fees, p.pending,
      p.yesBatch, p.noBatch, p.yesSide, p.noSide⟩,
    b.totalBid, b.totalAsk, b.world, b.batch, b.first, b.endSlot, t.low, t.step, t.lot, t.feeRate,
    byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9, byteArrayReadU64 d.ix 17,
    (Prepared.readBytes d.ticket.old.data).payer⟩

/-- Buyers reserve at their limit. Sellers can clear at the highest tick. -/
def limitPrice (v : Orders.Submission) : Nat :=
  v.low.toNat + v.step.toNat * (Depth.pick (v.buy == 1) v.tick 7).toNat

/-- All totals below use unbounded integers. The hold rounds the full
    notional upwards, even if only part of the order eventually fills. -/
def Amounts (v : Orders.Submission) (r : Orders.Reservation) : Prop :=
  let buy := v.buy == 1
  let yes := v.world == 0
  let amount := v.lots.toNat * limitPrice v
  r.totalBid.toNat = v.totalBid.toNat + (Depth.pick buy v.lots 0).toNat ∧
  r.totalAsk.toNat = v.totalAsk.toNat + (Depth.pick buy 0 v.lots).toNat ∧
  r.quote.toNat = (Depth.pick yes v.locks.yesCash v.locks.noCash).toNat +
    (if buy then amount else 0) ∧
  r.coins.toNat = (Depth.pick yes v.locks.yesCoin v.locks.noCoin).toNat +
    (Depth.pick buy 0 v.lots).toNat * v.lot.toNat ∧
  r.fees.toNat = v.locks.fees.toNat + (amount * v.rate.toNat + 999999) / 1000000 ∧
  r.pending.toNat = v.locks.pending.toNat + 1 ∧
  r.prior = bucket v.depth buy v.tick

/-- Both worlds must cover the combined fee hold and their own principal.
    The price and full notional must fit even for a seller. -/
def Funded (v : Orders.Submission) : Prop :=
  let yes := v.world == 0
  let l := v.locks
  limitPrice v < 2^64 ∧ v.lots.toNat * limitPrice v < 2^64 ∧
  ∃ r, Amounts v r ∧
    r.quote.toNat + r.fees.toNat ≤ l.cash.toNat ∧
    (Depth.pick yes l.noCash l.yesCash).toNat + r.fees.toNat ≤ l.cash.toNat ∧
    r.coins ≤ l.stock ∧ Depth.pick yes l.noCoin l.yesCoin ≤ l.stock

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
  let add := fun (level oldSize amount : UInt64) => if v.tick == level then oldSize + amount else oldSize
  let bid := fun level size => add level size (if v.buy == 1 then v.lots else 0)
  let ask := fun level size => add level size (if v.buy == 1 then 0 else v.lots)
  { old with totalBid := r.totalBid, totalAsk := r.totalAsk
             bid0 := bid 0 old.bid0, ask0 := ask 0 old.ask0
             bid1 := bid 1 old.bid1, ask1 := ask 1 old.ask1
             bid2 := bid 2 old.bid2, ask2 := ask 2 old.ask2
             bid3 := bid 3 old.bid3, ask3 := ask 3 old.ask3
             bid4 := bid 4 old.bid4, ask4 := ask 4 old.ask4
             bid5 := bid 5 old.bid5, ask5 := ask 5 old.ask5
             bid6 := bid 6 old.bid6, ask6 := ask 6 old.ask6
             bid7 := bid 7 old.bid7, ask7 := ask 7 old.ask7 }

def afterPosition (old : Position) (v : Orders.Submission) (r : Orders.Reservation) : Position :=
  let yes := v.world == 0
  { old with
    yesCash := Depth.pick yes r.quote old.yesCash, noCash := Depth.pick yes old.noCash r.quote
    yesCoin := Depth.pick yes r.coins old.yesCoin, noCoin := Depth.pick yes old.noCoin r.coins
    fees := r.fees, pending := r.pending
    yesBatch := Depth.pick yes v.batch old.yesBatch, noBatch := Depth.pick yes old.noBatch v.batch
    yesSide := Depth.pick yes v.buy old.yesSide, noSide := Depth.pick yes old.noSide v.buy }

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
