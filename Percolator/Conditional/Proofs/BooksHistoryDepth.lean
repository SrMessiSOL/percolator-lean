import Percolator.Conditional.Proofs.BooksHistoryFIFO

/-! The sum of all eight price levels fits because the handler checks
the whole side at each admission, starting from an empty book. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Flow

def size (a b c d e f g h : UInt64) :=
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat

def depthSize (d : Depth) (buy : Bool) :=
  if buy then size d.bid0 d.bid1 d.bid2 d.bid3 d.bid4 d.bid5 d.bid6 d.bid7
  else size d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 d.ask5 d.ask6 d.ask7

private theorem grow (a b c d e f g h i n : UInt64) (valid : i < 8) :
    size (Depth.increase a i 0 n) (Depth.increase b i 1 n) (Depth.increase c i 2 n)
      (Depth.increase d i 3 n) (Depth.increase e i 4 n) (Depth.increase f i 5 n)
      (Depth.increase g i 6 n) (Depth.increase h i 7 n) ≤ size a b c d e f g h + n.toNat := by
  have added (x : UInt64) : (x + n).toNat ≤ x.toNat + n.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_le _ _
  have ha := added a
  have hb := added b
  have hc := added c
  have hd := added d
  have he := added e
  have hf := added f
  have hg := added g
  have hh := added h
  rcases eight valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Depth.increase, size] <;> omega

private theorem growSide (b : Book) (v : Orders.Submission) (r : Orders.Reservation)
    (valid : v.tick < 8) (buy : Bool) :
    depthSize (Audit.Post.depth (Audit.Place.afterBook b v r)) buy ≤
      depthSize (Audit.Post.depth b) buy + (delta v buy).toNat := by
  cases buy
  · exact grow b.ask0 b.ask1 b.ask2 b.ask3 b.ask4 b.ask5 b.ask6 b.ask7 v.tick (delta v false) valid
  · exact grow b.bid0 b.bid1 b.bid2 b.bid3 b.bid4 b.bid5 b.bid6 b.bid7 v.tick (delta v true) valid

private theorem boundedStep (d : Audit.Place.Call) (ok : d.ok) (buy : Bool)
    (before : depthSize (Audit.Post.depth d.book.before) buy ≤ sideTotal d.book.before buy) :
    depthSize (Audit.Post.depth d.book.after) buy ≤ sideTotal d.book.after buy := by
  obtain ⟨_, _, _, _, _, r, amounts, book, _⟩ := Place.effect d ok
  have valid : d.order.tick < 8 := ((Place.success d).mp ok).2.2.2.2.2.1.1.2
  have added : sideTotal d.book.after buy = sideTotal d.book.before buy + (delta d.order buy).toNat := by
    rw [book]
    cases buy
    · exact amounts.2.1
    · exact amounts.1
  rw [added, book]
  exact Nat.le_trans (growSide _ _ _ valid buy) (Nat.add_le_add_right before _)

theorem bounded {k : Pubkey} {side : Bool} {i : UInt64} {b : Book}
    {ds : List Audit.Place.Call} {rows : List TicketRow}
    (admitted : Band k side i b ds rows) (buy : Bool) :
    depthSize (Audit.Post.depth b) buy ≤ sideTotal b buy := by
  induction admitted with
  | yes d ok _ =>
    obtain ⟨_, _, _, _, _, w, _, _, after, _⟩ := Books.openBooksEffect d ok
    rw [after]
    cases buy <;> exact Nat.le_refl _
  | no d ok _ =>
    obtain ⟨_, _, _, _, _, w, _, _, _, after, _⟩ := Books.openBooksEffect d ok
    rw [after]
    cases buy <;> exact Nat.le_refl _
  | take d _ _ ok _ _ _ ih => exact boundedStep d ok buy ih
  | skip d _ ok _ _ ih => exact boundedStep d ok buy ih

theorem room {k : Pubkey} {side : Bool} {i : UInt64} {b : Book}
    {ds : List Audit.Place.Call} {rows : List TicketRow}
    (admitted : Band k side i b ds rows) (buy : Bool) : depthSize (Audit.Post.depth b) buy < 2^64 :=
  Nat.lt_of_le_of_lt (bounded admitted buy) (by
    cases buy
    · exact b.totalAsk.toNat_lt
    · exact b.totalBid.toNat_lt)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
