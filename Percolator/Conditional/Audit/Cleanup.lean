import LeanSVM.Verify.PromiseSyntax
import Percolator.Conditional.Program

/-! # Close finished tickets and empty books

There is no signer requirement. The stored payer receives exactly the
account's balance. A ticket in a settled, non-void session must have been
posted. Neither action can touch a trader's position or the Reward vault.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Cleanup
open LeanSVM LeanSVM.Verify

svm_call Receipt accounts Percolator.Conditional.Cleanup.CloseTicket
  entry Percolator.Conditional.dispatch opcode 29 records ticket : Ticket, book : Book, decision : Session

svm_call Ledger accounts Percolator.Conditional.Cleanup.CloseBook
  entry Percolator.Conditional.dispatch opcode 30 records book : Book, decision : Session

def Receipt.Accounts (d : Receipt) : Prop :=
  (d.ticket.writable ∧ IsRecord d.ticket.old d.pid Ticket.size Ticket.marker) ∧
  (d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker) ∧
  IsRecord d.decision.old d.pid Session.size Session.marker ∧ d.payer.writable

def Receipt.Linked (d : Receipt) : Prop :=
  d.ix.size = 1 ∧ d.ticket.before.payer = d.payer.key ∧ d.ticket.before.book = d.book.key ∧
  d.book.before.decision = d.decision.key ∧
  (0 < d.decision.before.outcome ∧ d.decision.before.outcome ≤ 3) ∧
  (d.ticket.before.done = 1 ∨ d.decision.before.outcome = 3)

def Receipt.order (d : Receipt) : Percolator.Conditional.Cleanup.Order :=
  ⟨d.ticket.before.buy, d.ticket.before.lots, d.book.before.totalBid, d.book.before.totalAsk⟩

def Receipt.bidLots (d : Receipt) : UInt64 := if d.ticket.before.buy = 1 then d.ticket.before.lots else 0
def Receipt.askLots (d : Receipt) : UInt64 := if d.ticket.before.buy = 1 then 0 else d.ticket.before.lots

def Receipt.Allowed (d : Receipt) : Prop :=
  d.metas.length = 4 ∧ d.Distinct ∧ d.Accounts ∧ d.Linked ∧
  (d.ticket.before.buy ≤ 1 ∧ 0 < d.ticket.before.lots) ∧
  d.bidLots ≤ d.book.before.totalBid ∧ d.askLots ≤ d.book.before.totalAsk ∧
  d.payer.old.lamports.toNat + d.ticket.old.lamports.toNat < 2^64

def Ledger.Accounts (d : Ledger) : Prop :=
  (d.book.writable ∧ IsRecord d.book.old d.pid Book.size Book.marker) ∧
  IsRecord d.decision.old d.pid Session.size Session.marker ∧ d.payer.writable

def Ledger.Empty (d : Ledger) : Prop :=
  d.ix.size = 1 ∧ d.book.before.payer = d.payer.key ∧ d.book.before.decision = d.decision.key ∧
  (0 < d.decision.before.outcome ∧ d.decision.before.outcome ≤ 3) ∧
  (d.book.before.totalBid = 0 ∧ d.book.before.totalAsk = 0)

def Ledger.Allowed (d : Ledger) : Prop :=
  d.metas.length = 3 ∧ d.Distinct ∧ d.Accounts ∧ d.Empty ∧
  d.payer.old.lamports.toNat + d.book.old.lamports.toNat < 2^64

def Receipt.Effect : Prop := ∀ d : Receipt, d.ok →
  d.calls = [] ∧ d.ticket.Closed ∧
  d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.ticket.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧
  d.OnlyChanges [d.ticket.key, d.book.key, d.payer.key] ∧ d.book.OnlyDataChanges ∧
  d.book.after.totalBid.toNat + d.bidLots.toNat = d.book.before.totalBid.toNat ∧
  d.book.after.totalAsk.toNat + d.askLots.toNat = d.book.before.totalAsk.toNat ∧
  d.book.after = { d.book.before with totalBid := d.book.after.totalBid, totalAsk := d.book.after.totalAsk }

def Ledger.Effect : Prop := ∀ d : Ledger, d.ok →
  d.calls = [] ∧ d.book.Closed ∧
  d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.book.old.lamports.toNat ∧
  d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧ d.OnlyChanges [d.book.key, d.payer.key]

def OnlyIf : Prop := Receipt.ExactlyThisManyAccounts ∧ Ledger.ExactlyThisManyAccounts ∧
  (∀ d : Receipt, d.ok → d.Allowed) ∧ (∀ d : Ledger, d.ok → d.Allowed)

def Works : Prop := (∀ d : Receipt, d.Allowed → d.ok) ∧ (∀ d : Ledger, d.Allowed → d.ok)

def Promises : Prop := OnlyIf ∧ Works ∧ Receipt.Effect ∧ Ledger.Effect

end Percolator.Conditional.Audit.Cleanup
