import LeanSVM.Verify.PromiseSyntax
import Percolator.Conditional.Program

/-! # Op 20. Post one ticket against its sealed book

Posting needs no signature. The ticket identifies the position and the book.
The outcome, price and depth come from accounts. Neither the keeper nor the
user supplies a fill or fee. A void decision bypasses posting entirely.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Post
open LeanSVM LeanSVM.Verify
open Percolator.Reward.Rec (Reward)

svm_call Call accounts Orders.Post entry Percolator.Conditional.dispatch opcode 20
  records book : Book, position : Position, ticket : Ticket, decision : Session, terms : Terms, config : Reward

def Records (d : Call) : Prop :=
  IsRecord d.book.old d.pid Book.size Book.marker ∧
  (d.position.writable ∧ IsRecord d.position.old d.pid Position.size Position.marker) ∧
  (d.ticket.writable ∧ IsRecord d.ticket.old d.pid Ticket.size Ticket.marker) ∧
  IsRecord d.decision.old d.pid Session.size Session.marker ∧
  IsRecord d.terms.old d.pid Terms.size Terms.marker ∧
  (d.config.writable ∧ IsRecord d.config.old d.pid Reward.size Reward.marker)

def Ready (d : Call) : Prop :=
  d.ticket.before.position = d.position.key ∧ d.ticket.before.book = d.book.key ∧
  d.position.before.decision = d.decision.key ∧ d.book.before.decision = d.decision.key ∧
  d.decision.before.terms = d.terms.key ∧ d.decision.before.reward = d.config.key ∧
  d.terms.before.reward = d.config.key ∧ d.ticket.before.done = 0 ∧ d.book.before.closed = 1 ∧
  (d.decision.before.outcome = 1 ∨ d.decision.before.outcome = 2)

def depth (b : Book) : Depth :=
  ⟨b.bid0, b.bid1, b.bid2, b.bid3, b.bid4, b.bid5, b.bid6, b.bid7,
   b.ask0, b.ask1, b.ask2, b.ask3, b.ask4, b.ask5, b.ask6, b.ask7⟩

def observed (d : Call) : Orders.Sealed :=
  let b := d.book.before
  let t := d.ticket.before
  let p := d.position.before
  ⟨depth b, b.world, d.decision.before.outcome, b.price, b.tick, b.volume, b.burn,
    d.terms.before.lot, d.terms.before.feeRate, t.buy, t.tick, t.lots, t.prior,
    p.cash, p.stock, p.pending, d.config.before.pendingClaims⟩

def accepted (v : Orders.Sealed) : UInt64 :=
  Depth.pick (Orders.eligible (v.buy == 1) v.tick v.level) v.lots 0

def earlier (v : Orders.Sealed) : Nat :=
  (ahead v.depth (v.buy == 1) v.tick).toNat + v.prior.toNat

def capacity (v : Orders.Sealed) : Nat :=
  v.volume.toNat + (Depth.pick (v.buy == 1) 0 v.burn).toNat

/-- All intermediate balances, the priority offset and the fill must fit in
    one word. The fee must already be available before any sale proceeds. -/
def Fits (v : Orders.Sealed) (r : Orders.Posted) : Prop :=
  let buy := v.buy == 1
  let executable := Depth.pick (v.outcome == v.world + 1) (accepted v) 0
  ∃ notional : UInt64, notional.toNat = (accepted v).toNat * v.price.toNat ∧
  ∃ fee : UInt64, fee.toNat = (notional.toNat * v.rate.toNat + 999999) / 1000000 ∧
  ∃ committed : UInt64, committed.toNat + fee.toNat = v.committed.toNat ∧
  ∃ pending : UInt64, pending.toNat + 1 = v.pending.toNat ∧
  ∃ prior : UInt64, prior.toNat = earlier v ∧
  ∃ cap : UInt64, cap.toNat = capacity v ∧
  ∃ fill : UInt64, fill.toNat = Nat.min executable.toNat (cap.toNat - prior.toNat) ∧
  ∃ payment : UInt64, payment.toNat = fill.toNat * v.price.toNat ∧
  ∃ coins : UInt64, coins.toNat = fill.toNat * v.lot.toNat ∧
  ∃ net : UInt64, net.toNat + fee.toNat = v.cash.toNat ∧
  ∃ debited : UInt64, debited.toNat + (Depth.pick buy payment 0).toNat = net.toNat ∧
  ∃ cash : UInt64, cash.toNat = debited.toNat + (Depth.pick buy 0 payment).toNat ∧
  ∃ sold : UInt64, sold.toNat + (Depth.pick buy 0 coins).toNat = v.stock.toNat ∧
  ∃ stock : UInt64, stock.toNat = sold.toNat + (Depth.pick buy coins 0).toNat ∧
  (⟨cash, stock, pending, committed, fill, fee⟩ : Orders.Posted) = r

def Allowed (d : Call) : Prop :=
  d.metas.length = 6 ∧ d.ix.size = 1 ∧ d.Distinct ∧ Records d ∧ Ready d ∧
  ∃ r, Fits (observed d) r

def OnlyIf : Prop := Call.ExactlyThisManyAccounts ∧ ∀ d : Call, d.ok → Allowed d
def Works : Prop := ∀ d : Call, Allowed d → d.ok

/-- The winning book trades in priority order. Both books pay on all
    accepted lots. On the losing book only the fee can change balances. -/
def Accounting (v : Orders.Sealed) (r : Orders.Posted) : Prop :=
  r.pending.toNat + 1 = v.pending.toNat ∧
  r.committed.toNat + r.fee.toNat = v.committed.toNat ∧
  r.fee.toNat = ((accepted v).toNat * v.price.toNat * v.rate.toNat + 999999) / 1000000 ∧
  r.fill.toNat = Nat.min (Depth.pick (v.outcome == v.world + 1) (accepted v) 0).toNat
    (capacity v - earlier v) ∧
  (v.buy = 1 →
    r.cash.toNat + r.fill.toNat * v.price.toNat + r.fee.toNat = v.cash.toNat ∧
    r.stock.toNat = v.stock.toNat + r.fill.toNat * v.lot.toNat) ∧
  (v.buy ≠ 1 →
    r.cash.toNat + r.fee.toNat = v.cash.toNat + r.fill.toNat * v.price.toNat ∧
    r.stock.toNat + r.fill.toNat * v.lot.toNat = v.stock.toNat) ∧
  (v.outcome ≠ v.world + 1 →
    r.fill.toNat = 0 ∧ r.cash.toNat + r.fee.toNat = v.cash.toNat ∧ r.stock = v.stock)

/-- Only three records change, and only the displayed fields. The ticket
    becomes ineligible for another posting. There is no token transfer. -/
def Effect : Prop := ∀ d : Call, d.ok →
  d.calls = [] ∧ d.OnlyChanges [d.position.key, d.ticket.key, d.config.key] ∧
  d.position.OnlyDataChanges ∧ d.ticket.OnlyDataChanges ∧ d.config.OnlyDataChanges ∧
  d.ticket.after = { d.ticket.before with done := 1 } ∧
  ∃ r, Accounting (observed d) r ∧
    (Orders.settle (observed d) d.c.slot).eval = .ok r ∧
    d.position.after = { d.position.before with cash := r.cash, stock := r.stock, pending := r.pending } ∧
    d.config.after = { d.config.before with pendingClaims := r.committed }

def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.Post
