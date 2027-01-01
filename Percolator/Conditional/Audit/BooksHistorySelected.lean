import Percolator.Conditional.Audit.BooksHistory

/-! # From observed admissions and sealed books to the selected accounting rows

The witness describes the relevant calls, their account continuity, and
how the rows were read from their tickets and books. It supplies neither
offsets nor an equality of initial and final balances. Independent changes
to these accounts are excluded by continuity. This is not a proof that an
arbitrary transaction list contains every relevant call.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Flow Percolator.Conditional.Conservation

/-- A posted row must refer to this book as sealed, the lot size of
this session and the winning outcome. -/
def Quote (b : Book) (lot : UInt64) (buy : Bool) (t : TicketRow) : Prop :=
  Matches (Post.depth b) b.tick b.volume b.burn b.price lot buy t

/-- Split the same admission trace into its sixteen price queues.
The order inside each queue is fixed by the admissions. -/
def Complete (s : Books.SealCall) (lot : UInt64) (bids asks : List TicketRow) : Prop :=
  ∃ (ds : List Place.Call) (buys sells : UInt64 → List TicketRow),
    (∀ i, i < 8 → Band s.book.key true i s.book.before ds (buys i)) ∧
    (∀ i, i < 8 → Band s.book.key false i s.book.before ds (sells i)) ∧
    bids = [7, 6, 5, 4, 3, 2, 1, 0].flatMap buys ∧
    asks = [0, 1, 2, 3, 4, 5, 6, 7].flatMap sells ∧
    (∀ t ∈ bids, Quote s.book.after lot true t) ∧ (∀ t ∈ asks, Quote s.book.after lot false t)

structure SameBook (won : Bool) (session : Pubkey) (s : Books.SealCall) (d : Books.Combine) : Prop where
  program : s.pid = d.pid
  market : s.decision.key = session ∧ d.decision.key = session
  terms : s.terms.key = d.terms.key ∧ s.terms.before = d.terms.before
  key : (if won then d.yes.key else d.no.key) = s.book.key
  contents : (if won then d.yes.before else d.no.before) = s.book.after

/-- Chronological combinations, with the winning seal and both sets of
receipts. The other side is refunded except for its posting fees. -/
inductive Combined (won : Bool) (session : Pubkey) : Batches.Totals → List TicketRow → Prop where
  | nil : Combined won session ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0, 0, 0, 0⟩ []
  | next {prior bids asks other} (s : Books.SealCall) (d : Books.Combine)
      (earlier : Combined won session (Books.totals d.decision.before) prior)
      (closed : s.ok) (consumed : d.ok) (link : SameBook won session s d)
      (book : Complete s d.terms.before.lot bids asks)
      (lost : ∀ t ∈ other, t.v.outcome ≠ t.v.world + 1) :
      Combined won session (Books.totals d.decision.after) (prior ++ ((bids ++ asks) ++ other))

/-- A void decision has no postings. An executed decision reads the
counters of the last combination. -/
inductive Closed (won : Bool) (session : Pubkey) (v : Close.View) (slot deadline : UInt64) :
    List TicketRow → Prop where
  | void (expired : ReserveProofs.voided v slot deadline = true) : Closed won session v slot deadline []
  | live {rows} (valid : ReserveProofs.voided v slot deadline = false)
      (traced : Combined won session (last v) rows) : Closed won session v slot deadline rows

def Selection : Prop := ∀ (won : Bool) (session : Pubkey) (v : Close.View) (slot deadline : UInt64)
    (rows : List TicketRow), Closed won session v slot deadline rows → Selected v slot deadline won rows

end Percolator.Conditional.Audit.BooksHistory
