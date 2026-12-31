import Percolator.Conditional.Impl.Layout
import LeanSVM.Verify.HandlerClosesForm

/-! # Return the rent of finished tickets and books

After settlement the two book totals count lots in tickets still open.
The depth buckets, FIFO offsets and clearing fields are never decremented.
Posting another ticket therefore sees exactly the same fill as before.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Cleanup
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch

accounts CloseTicket := ticket, book, decision, payer
accounts CloseBook := book, decision, payer

structure Order where
  buy : UInt64
  lots : UInt64
  bids : UInt64
  asks : UInt64

structure Totals where
  bids : UInt64
  asks : UInt64

abbrev bad := Err.invalidAccountData

@[inline] def subtract (v : Order) : Scalar Totals := do
  Scalar.require (v.buy <= 1 && v.lots > 0) bad
  let bids ← Scalar.sub v.bids (if v.buy == 1 then v.lots else 0)
  let asks ← Scalar.sub v.asks (if v.buy == 1 then 0 else v.lots)
  return ⟨bids, asks⟩

open CloseTicket in
@[inline] def closeTicketBase (_ : UInt64) : Handler 2 (Fin count) 1 Order Totals where
  targets := vec2 ticket book
  specs := [(ticket, Ticket.account {writable := true}), (book, Book.account {writable := true}),
    (decision, Session.account {}), (payer, {writable := true})]
  distinct := [(ticket, book)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Ticket.q.payer ticket) (.account payer)) bad
    check (← same (Ticket.q.book ticket) (.account book)) bad
    check (← same (Book.q.decision book) (.account decision)) bad
    let outcome ← Session.q.outcome decision
    check (outcome > 0 && outcome <= 3) bad
    check ((← Ticket.q.done ticket) == 1 || outcome == 3) bad
    return ⟨← Ticket.q.buy ticket, ← Ticket.q.lots ticket, ← Book.q.totalBid book, ← Book.q.totalAsk book⟩
  compute := fun v _ => subtract v
  fields := fun i _ _ r => vec2 Writes.nil (Book.set [.totalBid r.bids, .totalAsk r.asks]) i
  event := fun v _ r => ⟨29, v.buy, v.lots, r.bids, r.asks⟩

@[inline] def closeTicket (now : UInt64) : Handler 2 (Fin CloseTicket.count) 1 Order Totals :=
  (closeTicketBase now).closes 0 CloseTicket.payer

open CloseBook in
@[inline] def closeBookBase (_ : UInt64) : Handler 1 (Fin count) 1 Unit Unit where
  targets := fun _ => book
  specs := [(book, Book.account {writable := true}), (decision, Session.account {}),
    (payer, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Book.q.payer book) (.account payer)) bad
    check (← same (Book.q.decision book) (.account decision)) bad
    let outcome ← Session.q.outcome decision
    check (outcome > 0 && outcome <= 3) bad
    check ((← Book.q.totalBid book) == 0 && (← Book.q.totalAsk book) == 0) bad
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨30, slot, 0, 0, 0⟩

@[inline] def closeBook (now : UInt64) : Handler 1 (Fin CloseBook.count) 1 Unit Unit :=
  (closeBookBase now).closes 0 CloseBook.payer

end Percolator.Conditional.Cleanup
