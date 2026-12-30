import Signal
import Fee
import Priority

/-!
# From a specific peer price to an actual coalition payment

The first lemma groups the removed orders first. The priority lemma
also permits arbitrary interleavings. This argument is independent of
priority since all eligible orders pay. Other orders, grid and rate stay
fixed. The conclusion is for a valid fee-bearing decision only.
-/
set_option autoImplicit false

namespace ConditionalReward.Link
open Signal.Peer

def depth (xs : List Order) : Fee.Book := ⟨fun p => bids p xs, fun p => asks p xs⟩

def eligible (p : Nat) (xs : List Order) := bids p xs + asks p xs

def levy (rate den p : Nat) : List Order → Nat
  | [] => 0
  | x :: xs => Fee.up (rate * p * eligible p [x]) den + levy rate den p xs

theorem append (p : Nat) (xs ys : List Order) :
    bids p (xs ++ ys) = bids p xs + bids p ys ∧
    asks p (xs ++ ys) = asks p xs + asks p ys := by
  induction xs with
  | nil => simp [bids, asks]
  | cons o os ih =>
    cases o <;> simp only [List.cons_append, bids, asks, ih.1, ih.2, Nat.add_assoc, and_self]

theorem covered (rate den p : Nat) (xs : List Order) (hd : 0 < den) :
    rate * p * eligible p xs ≤ levy rate den p xs * den := by
  induction xs with
  | nil => simp [levy, eligible, bids, asks]
  | cons x xs ih =>
    have add : eligible p (x :: xs) = eligible p [x] + eligible p xs := by
      have both := append p [x] xs
      rw [List.singleton_append] at both
      unfold eligible
      omega
    rw [add, Nat.mul_add, levy, Nat.add_mul]
    exact Nat.add_le_add (Fee.up_covers _ hd) ih

theorem unique {grid : List Nat} (positive : ∀ t ∈ grid, 0 < t)
    {xs : List Entry} {p : Nat} (seen : reference grid xs = some p) :
    Fee.Unique grid (depth (peers xs)) p := by
  obtain ⟨mem, _, _, best⟩ := reference_sound seen
  exact ⟨mem, fun t ht ne => best t ht (positive t ht) ne⟩

theorem changed_reference_costs {grid : List Nat} (positive : ∀ t ∈ grid, 0 < t)
    {full kept : List Entry} {removed : List Order} {p q rate den : Nat}
    (partition : peers full = removed ++ peers kept)
    (seen : reference grid full = some p) (other : reference grid kept = some q)
    (changed : p ≠ q) (r : 0 < rate) (d : 0 < den) :
    0 < levy rate den p removed := by
  have u := unique positive seen
  rw [partition] at u
  have v := unique positive other
  have del : Fee.Deleted (depth (removed ++ peers kept)) (depth (peers kept)) := by
    intro t
    dsimp only [depth]
    have both := append t removed (peers kept)
    omega
  apply Fee.coalition_pays u v changed del r (reference_sound seen).2.1 (den := den)
  dsimp only [depth]
  obtain ⟨b, a⟩ := append p removed (peers kept)
  rw [b, a, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact covered rate den p removed d

/-- Volume ignores the ordering of the queue, including the positions
    of orders from an arbitrary group of owners. -/
theorem perm_depth {xs ys : List Order} (perm : xs.Perm ys) :
    depth xs = depth ys := by
  have sums : ∀ p, bids p xs = bids p ys ∧ asks p xs = asks p ys := by
    intro p
    induction perm with
    | nil => exact ⟨rfl, rfl⟩
    | cons x h ih => cases x <;> simp [bids, asks, ih.1, ih.2]
    | swap x y xs =>
      cases x <;> cases y <;> simp [bids, asks, Nat.add_left_comm]
    | trans _ _ left right =>
      exact ⟨left.1.trans right.1, left.2.trans right.2⟩
  unfold depth
  rw [show (fun p => bids p xs) = (fun p => bids p ys) from funext (fun p => (sums p).1),
      show (fun p => asks p xs) = (fun p => asks p ys) from funext (fun p => (sums p).2)]

/-- After adding orders on a fixed grid the selected price is still
    sufficiently deep. If the price changed, the extra group owes a
    positive sum under the rounded-up eligible-quantity charge. -/
theorem priority_costs {x minimum rate den : Nat} {xs : List Nat} (rank : Nat → Nat)
    (positive : ∀ p ∈ x :: xs, 0 < p)
    {full kept removed : List Order} (perm : full.Perm (removed ++ kept))
    (r : 0 < rate) (d : 0 < den)
    (enough : minimum ≤ Fee.volume (depth kept) (Priority.best rank (depth kept) x xs)) :
    minimum ≤ Fee.volume (depth full) (Priority.best rank (depth full) x xs) ∧
    (Priority.best rank (depth full) x xs ≠ Priority.best rank (depth kept) x xs →
     0 < levy rate den (Priority.best rank (depth full) x xs) removed) := by
  rw [perm_depth perm]
  have del : Fee.Deleted (depth (removed ++ kept)) (depth kept) := by
    intro t
    dsimp only [depth]
    have both := append t removed kept
    omega
  refine ⟨Priority.depth_preserved x xs del enough, ?_⟩
  intro changed
  have after := Priority.best_selected rank (depth (removed ++ kept)) x xs
  have prior := Priority.best_selected rank (depth kept) x xs
  apply Priority.coalition_pays after prior changed del r (positive _ after.1) (den := den)
  let p := Priority.best rank (depth (removed ++ kept)) x xs
  change rate * p * ((bids p (removed ++ kept) - bids p kept) +
    (asks p (removed ++ kept) - asks p kept)) ≤ levy rate den p removed * den
  obtain ⟨b, a⟩ := append p removed kept
  rw [b, a, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact covered rate den p removed d

#print axioms priority_costs
#print axioms changed_reference_costs
end ConditionalReward.Link
