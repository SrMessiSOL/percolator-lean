import Percolator.Conditional.Audit.BooksHistory
import Percolator.Conditional.Proofs.Books
import Percolator.Conditional.Proofs.Place

/-! # FIFO prefixes are derived from successful admissions. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Flow

def delta (v : Orders.Submission) (buy : Bool) :=
  if buy then Depth.pick (v.buy == 1) v.lots 0 else Depth.pick (v.buy == 1) 0 v.lots

theorem eight {i : UInt64} (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.reduceToNat] at h ⊢
  omega

private theorem cell (b : Book) (v : Orders.Submission) (r : Orders.Reservation)
    (buy : Bool) (i : UInt64) (lt : i < 8) :
    bucket (Audit.Post.depth (Audit.Place.afterBook b v r)) buy i =
      Depth.increase (bucket (Audit.Post.depth b) buy i) v.tick i (delta v buy) := by
  rcases eight lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases buy <;> rfl

private theorem total (d : Audit.Place.Call) {r : Orders.Reservation}
    (amounts : Audit.Place.Amounts d.order r)
    (book : d.book.after = Audit.Place.afterBook d.book.before d.order r) (buy : Bool) :
    sideTotal d.book.after buy = sideTotal d.book.before buy + (delta d.order buy).toNat := by
  rw [book]
  cases buy
  · exact amounts.2.1
  · exact amounts.1

private theorem smaller (b : Book) (buy : Bool) : sideTotal b buy < 2^64 := by
  cases buy
  · exact b.totalAsk.toNat_lt
  · exact b.totalBid.toNat_lt

private theorem empty (k : Pubkey) (w : Batches.Window) (world : UInt64) (payer : Pubkey)
    (buy : Bool) (i : UInt64) (lt : i < 8) :
    FIFO i [] (levelQty (Audit.Books.blank k w world payer) buy i) ∧
    levelQty (Audit.Books.blank k w world payer) buy i ≤ sideTotal (Audit.Books.blank k w world payer) buy := by
  have zero : levelQty (Audit.Books.blank k w world payer) buy i = 0 := by
    rcases eight lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases buy <;> rfl
  rw [zero]
  exact ⟨.nil, Nat.zero_le _⟩

theorem ticketOrder : TicketOrder := by
  intro key buy i b ds rows lt submitted
  induction submitted with
  | yes d ok _ =>
    obtain ⟨_, _, _, _, _, w, _, _, after, _⟩ := Books.openBooksEffect d ok
    rw [after]
    exact empty _ _ _ _ _ _ lt
  | no d ok _ =>
    obtain ⟨_, _, _, _, _, w, _, _, _, after, _⟩ := Books.openBooksEffect d ok
    rw [after]
    exact empty _ _ _ _ _ _ lt
  | take d t _ ok _ atPrice ticket ih =>
    obtain ⟨_, _, _, _, _, r, amounts, book, _, receipt⟩ := Place.effect d ok
    obtain ⟨side, price⟩ := atPrice
    have sum := total d amounts book buy
    have added : delta d.order buy = d.order.lots := by
      rw [delta, side]
      cases buy <;> rfl
    rw [added] at sum
    have bound := smaller d.book.after buy
    have fit : levelQty d.book.before buy i + d.order.lots.toNat < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right ih.2 _) (sum ▸ bound)
    have changed : levelQty d.book.after buy i = levelQty d.book.before buy i + d.order.lots.toNat := by
      unfold levelQty at fit ⊢
      rw [book, cell _ _ _ _ _ lt, price, added, Depth.increase, beq_self_eq_true, ite_eq_left rfl,
        UInt64.toNat_add, Nat.mod_eq_of_lt fit]
    obtain ⟨_, tick, size, offset⟩ := ticket
    rw [receipt] at tick size offset
    have past : r.prior = bucket d.order.depth (d.order.buy == 1) d.order.tick :=
      amounts.2.2.2.2.2.2
    rw [side, price] at past
    change t.v.prior = r.prior at offset
    rw [past] at offset
    rw [changed]
    refine ⟨?_, ?_⟩
    · change t.v.lots = d.order.lots at size
      rw [← size]
      exact .next ih.1 t (tick.trans price) (congrArg UInt64.toNat offset)
    · rw [sum]
      exact Nat.add_le_add_right ih.2 _
  | skip d _ ok _ elsewhere ih =>
    obtain ⟨_, _, _, _, _, r, amounts, book, _⟩ := Place.effect d ok
    have sum := total d amounts book buy
    have kept : levelQty d.book.after buy i = levelQty d.book.before buy i := by
      unfold levelQty
      rw [book, cell _ _ _ _ _ lt]
      by_cases price : d.order.tick = i
      · have side : (d.order.buy == 1) ≠ buy := fun equal => elsewhere ⟨equal, price⟩
        have zero : delta d.order buy = 0 := by
          unfold delta
          cases buy <;> cases h : (d.order.buy == 1) <;> first | rfl | exact absurd h side
        simp only [Depth.increase, price, zero, beq_self_eq_true, ↓reduceIte, UInt64.add_zero]
      · simp [Depth.increase, price]
    rw [kept, sum]
    exact ⟨ih.1, Nat.le_trans ih.2 (Nat.le_add_right _ _)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
