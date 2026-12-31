import Percolator.Conditional.Audit.Books
import Percolator.Conditional.Audit.Place
import Percolator.Conditional.Conservation

/-! # Which orders the on-chain book contains

One projection of the *same* admission sequence per side and price.
An included row reads the ticket that placement created. Its prefix is
not supplied by the projection. A skipped placement must be on another
side or at another price. A projection starts at a fresh pair of books.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Flow

def quantity (b : Book) (buy : Bool) (tick : UInt64) :=
  (bucket (Post.depth b) buy tick).toNat

def sideTotal (b : Book) (buy : Bool) := if buy then b.totalBid.toNat else b.totalAsk.toNat

def here (d : Place.Call) (buy : Bool) (tick : UInt64) : Prop :=
  (d.order.buy == 1) = buy ∧ d.order.tick = tick

def sameTicket (d : Place.Call) (t : TicketRow) : Prop :=
  t.v.buy = d.ticket.after.buy ∧ t.v.tick = d.ticket.after.tick ∧
  t.v.lots = d.ticket.after.lots ∧ t.v.prior = d.ticket.after.prior

inductive Band (key : Pubkey) (buy : Bool) (i : UInt64) :
    Book → List Place.Call → List TicketRow → Prop where
  | yes (d : Books.Start) (ok : d.ok) (same : d.yes.key = key) :
      Band key buy i d.yes.after [] []
  | no (d : Books.Start) (ok : d.ok) (same : d.no.key = key) :
      Band key buy i d.no.after [] []
  | take {ds rows} (d : Place.Call) (t : TicketRow)
      (old : Band key buy i d.book.before ds rows) (ok : d.ok) (same : d.book.key = key)
      (atPrice : here d buy i) (ticket : sameTicket d t) :
      Band key buy i d.book.after (ds ++ [d]) (rows ++ [t])
  | skip {ds rows} (d : Place.Call)
      (old : Band key buy i d.book.before ds rows) (ok : d.ok) (same : d.book.key = key)
      (elsewhere : ¬ here d buy i) :
      Band key buy i d.book.after (ds ++ [d]) rows

/-- In chronological order the ticket prefix equals the number of lots
already submitted to this level. The end index is its final size. -/
inductive FIFO (tick : UInt64) : List TicketRow → Nat → Prop where
  | nil : FIFO tick [] 0
  | next {rows n} (old : FIFO tick rows n) (t : TicketRow)
      (atPrice : t.v.tick = tick) (prefixLots : t.v.prior.toNat = n) :
      FIFO tick (rows ++ [t]) (n + t.v.lots.toNat)

def TicketOrder : Prop :=
  ∀ (key : Pubkey) (buy : Bool) (i : UInt64) (b : Book) (ds : List Place.Call) (rows : List TicketRow),
    i < 8 → Band key buy i b ds rows →
      FIFO i rows (quantity b buy i) ∧ quantity b buy i ≤ sideTotal b buy

end Percolator.Conditional.Audit.BooksHistory
