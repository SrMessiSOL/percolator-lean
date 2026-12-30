import Percolator.Conditional.Audit.Post

/-! # Posting one decision's receipts

The positions are a fixed list of position addresses for this decision.
A ticket is a separate account from the positions and Reward. Its address
can occur anywhere in the proposed sequence. No uniqueness of tickets is
assumed. Time may pass and the instructions may be in different transactions
as long as the account contents are preserved between postings.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.History
open LeanSVM LeanSVM.Verify

structure Market where
  program : Pubkey
  session : Pubkey
  reward : Pubkey
  positions : List Pubkey
  once : positions.Nodup
  separate : reward ∉ positions

structure ForMarket (m : Market) (d : Post.Call) : Prop where
  program : d.pid = m.program
  session : d.decision.key = m.session
  config : d.config.key = m.reward
  trader : d.position.key ∈ m.positions
  other : d.ticket.key ∉ m.positions
  separate : d.ticket.key ≠ m.reward

inductive Posted (m : Market) : Chain → List Post.Call → Chain → Prop where
  | nil (c : Chain) : Posted m c [] c
  | step {c last : Chain} {ds : List Post.Call} (d : Post.Call)
      (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k)
      (here : ForMarket m d) (ok : d.ok) (tail : Posted m d.after ds last) :
      Posted m c (d :: ds) last

def tickets (ds : List Post.Call) := ds.map fun d => d.ticket.key

def ticketUnused (c : Chain) (key : Pubkey) : Prop :=
  (Ticket.readBytes (c.acctOrEmpty key).data).done = 0

/-- A receipt already consumed at the beginning cannot be posted. Every
    successful posting sequence consumes distinct receipts. -/
def Once : Prop := ∀ (m : Market) (c last : Chain) (ds : List Post.Call),
  Posted m c ds last →
    (tickets ds).Nodup ∧ ∀ key ∈ tickets ds, ticketUnused c key

end Percolator.Conditional.Audit.History
