import Percolator.Conditional.Proofs.BooksHistoryDepth

/-! # Pass from within-price prefixes to a price-ordered book -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Flow

def atTick (d : Depth) (buy : Bool) (level i : UInt64) : Nat :=
  if Orders.eligible buy i level then (bucket d buy i).toNat else 0

def order : Bool → List UInt64
  | true => [7, 6, 5, 4, 3, 2, 1, 0]
  | false => [0, 1, 2, 3, 4, 5, 6, 7]

def volume (d : Depth) (buy : Bool) (level : UInt64) : List UInt64 → Nat
  | [] => 0
  | i :: tail => atTick d buy level i + volume d buy level tail

def ordered (d : Depth) (buy : Bool) (level : UInt64) : List UInt64 → Nat → Prop
  | [], _ => True
  | i :: tail, prior =>
    i < 8 ∧ (Orders.eligible buy i level = true → (ahead d buy i).toNat = prior) ∧
    ordered d buy level tail (prior + atTick d buy level i)

variable {d : Depth} {buy : Bool} {level price peer burn lot i : UInt64} {start : Nat}

private theorem join {xs ys : List Fills.Order}
    (x : Fills.BookSide d buy level start xs)
    (y : Fills.BookSide d buy level (start + Fills.available buy level xs) ys) :
    Fills.BookSide d buy level start (xs ++ ys) := by
  induction xs generalizing start with
  | nil => simpa only [Fills.available, Fills.total, Nat.add_zero, List.nil_append] using y
  | cons o rest ih =>
    rw [List.cons_append, Fills.BookSide]
    rw [Fills.BookSide] at x
    refine ⟨x.1, ih x.2 ?_⟩
    unfold Fills.available at y ⊢
    rw [Fills.total, ← Nat.add_assoc] at y
    exact y

private theorem across (buy : Bool) (level : UInt64) (xs ys : List Fills.Order) :
    Fills.available buy level (xs ++ ys) =
      Fills.available buy level xs + Fills.available buy level ys := by
  unfold Fills.available
  induction xs with
  | nil => simp [Fills.total]
  | cons o rest ih => rw [List.cons_append, Fills.total, ih, Fills.total, Nat.add_assoc]

private theorem group {rows : List TicketRow} {n : Nat}
    (queue : FIFO i rows n)
    (binds : ∀ t ∈ rows, Matches d level peer burn price lot buy t)
    (priority : Orders.eligible buy i level = true → (ahead d buy i).toNat = start) :
    Fills.BookSide d buy level start (rows.map TicketRow.order) ∧
    Fills.available buy level (rows.map TicketRow.order) = if Orders.eligible buy i level then n else 0 := by
  induction queue with
  | nil =>
    refine ⟨trivial, ?_⟩
    simp [Fills.available, Fills.total]
  | @next rows n old t tick prefixLots ih =>
    obtain ⟨side, amount⟩ := ih fun x hx => binds x (List.mem_append_left _ hx)
    have h := binds t (List.mem_append_right _ List.mem_cons_self)
    rw [List.map_append, List.map_cons, List.map_nil]
    refine ⟨join side ?_, ?_⟩
    · rw [Fills.BookSide]
      refine ⟨fun ok => ?_, trivial⟩
      change Orders.eligible buy t.v.tick level = true at ok
      rw [tick] at ok
      have limit := (posting t.ok).earlierFits
      unfold earlierLots at limit
      have direction : (t.v.buy == 1) = buy := by rw [h.side]; cases buy <;> rfl
      rw [direction, h.depth, tick, prefixLots, priority ok] at limit
      change (ahead d buy t.v.tick).toNat + t.v.prior.toNat = _ ∧ _
      rw [amount, tick, priority ok, prefixLots, ite_eq_left ok]
      exact ⟨rfl, limit⟩
    · rw [across, amount]
      have one : Fills.available buy level [t.order] =
          if Orders.eligible buy i level then t.v.lots.toNat else 0 := by
        simp [Fills.available, Fills.total, Fills.accepted, TicketRow.order, Depth.pick, tick]
        split <;> rfl
      rw [one]
      split <;> simp

theorem series {key : Pubkey} {b : Book} {ds : List Audit.Place.Call}
    {groups : UInt64 → List TicketRow} {ticks : List UInt64}
    (history : ∀ k, k < 8 → Band key buy k b ds (groups k))
    (pairs : ∀ t ∈ ticks.flatMap groups, Matches (Audit.Post.depth b) level peer burn price lot buy t)
    (ok : ordered (Audit.Post.depth b) buy level ticks start) :
    Fills.BookSide (Audit.Post.depth b) buy level start ((ticks.flatMap groups).map TicketRow.order) ∧
    Fills.available buy level ((ticks.flatMap groups).map TicketRow.order) =
      volume (Audit.Post.depth b) buy level ticks := by
  induction ticks generalizing start with
  | nil => exact ⟨trivial, rfl⟩
  | cons k ks ih =>
    rw [ordered] at ok
    rw [List.flatMap_cons] at pairs ⊢
    have chain := (ticketOrder _ _ _ _ _ _ ok.1 (history k ok.1)).1
    obtain ⟨head, headLots⟩ := group chain (fun t ht => pairs t (List.mem_append_left _ ht)) ok.2.1
    obtain ⟨tail, tailLots⟩ := ih (fun t ht => pairs t (List.mem_append_right _ ht)) ok.2.2
    rw [List.map_append, across, headLots, tailLots]
    exact ⟨join head (by rw [headLots]; exact tail), rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
