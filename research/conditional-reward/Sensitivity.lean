import Std

/-!
# Price sensitivity of two-sided batch auctions

Prices use a fixed grid. A clearing price maximizes external matched volume
on that grid. The proofs cover every possible choice among tied maximizers.
Quantities are in base atoms. Each book may lose up to its own parameter k.

The result concerns removal of orders at fixed observation times and weights.
It does not establish that traders report their beliefs, that any party has
a particular capital bound, or that the remaining liquidity is adequate.
-/

set_option autoImplicit false

namespace ConditionalReward.Sensitivity

structure Depth where
  demand : Nat
  supply : Nat

abbrev Book := Nat → Depth

def volume (b : Book) (p : Nat) : Nat :=
  min (b p).demand (b p).supply

/-- A deletion can only reduce each side, by at most k at each price. -/
def Deletion (before after : Book) (k : Nat) : Prop :=
  ∀ p, (after p).demand ≤ (before p).demand ∧
    (before p).demand ≤ (after p).demand + k ∧
    (after p).supply ≤ (before p).supply ∧
    (before p).supply ≤ (after p).supply + k

def addOver {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => f a + addOver f rest

private theorem addOver_append {α : Type} (f : α → Nat) (xs ys : List α) :
    addOver f (xs ++ ys) = addOver f xs + addOver f ys := by
  induction xs with
  | nil => simp [addOver]
  | cons x xs ih => simp only [List.cons_append, addOver, ih, Nat.add_assoc]

private theorem addOver_mono {α : Type} {f g : α → Nat}
    (h : ∀ x, f x ≤ g x) (xs : List α) : addOver f xs ≤ addOver g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (h x) ih

structure Order where
  buy : Bool
  limit : Nat
  quantity : Nat

def demandAt (p : Nat) (o : Order) : Nat :=
  if o.buy = true ∧ p ≤ o.limit then o.quantity else 0

def supplyAt (p : Nat) (o : Order) : Nat :=
  if o.buy = false ∧ o.limit ≤ p then o.quantity else 0

def book (orders : List Order) (p : Nat) : Depth :=
  ⟨addOver (demandAt p) orders, addOver (supplyAt p) orders⟩

/-- A bound on total deleted quantity suffices, irrespective of order count. -/
theorem removeOrders (kept removed : List Order) {k : Nat}
    (small : addOver Order.quantity removed ≤ k) :
    Deletion (book (kept ++ removed)) (book kept) k := by
  intro p
  have d : addOver (demandAt p) removed ≤ k := by
    refine Nat.le_trans (addOver_mono (f := demandAt p) (g := Order.quantity) ?_ removed) small
    intro o
    unfold demandAt
    split <;> omega
  have s : addOver (supplyAt p) removed ≤ k := by
    refine Nat.le_trans (addOver_mono (f := supplyAt p) (g := Order.quantity) ?_ removed) small
    intro o
    unfold supplyAt
    split <;> omega
  simp only [book, addOver_append]
  omega

variable {before after : Book} {ticks : List Nat} {k peak p lo hi : Nat}

theorem volumeLoss (del : Deletion before after k) (price : Nat) :
    volume after price ≤ volume before price ∧
    volume before price ≤ volume after price + k := by
  obtain ⟨d, d', s, s'⟩ := del price
  unfold volume
  omega

def Clears (ticks : List Nat) (b : Book) (p : Nat) : Prop :=
  p ∈ ticks ∧ ∀ t ∈ ticks, volume b t ≤ volume b p

/-- Equivalent to V(p) ≥ M - k when M is the original peak volume. -/
def Envelope (ticks : List Nat) (b : Book) (peak k p : Nat) : Prop :=
  p ∈ ticks ∧ volume b peak ≤ volume b p + k

theorem clearingInEnvelope (original : Clears ticks before peak)
    (del : Deletion before after k) (clears : Clears ticks after p) :
    Envelope ticks before peak k p ∧ volume before peak ≤ volume after p + k := by
  have lost := (volumeLoss del peak).2
  have best := clears.2 peak original.1
  have upper := (volumeLoss del p).1
  exact ⟨⟨clears.1, by omega⟩, by omega⟩

theorem sufficientDepth (original : Clears ticks before peak)
    (del : Deletion before after k) (clears : Clears ticks after p)
    (minimum : Nat) (margin : minimum + k ≤ volume before peak) :
    minimum ≤ volume after p := by
  have := (clearingInEnvelope original del clears).2
  omega

def Enclosed (ticks : List Nat) (b : Book) (k lo hi : Nat) : Prop :=
  ∃ peak, Clears ticks b peak ∧ ∀ t, Envelope ticks b peak k t → lo ≤ t ∧ t ≤ hi

theorem priceBounds (box : Enclosed ticks before k lo hi)
    (del : Deletion before after k) (clears : Clears ticks after p) : lo ≤ p ∧ p ≤ hi := by
  obtain ⟨_, original, enclosed⟩ := box
  exact enclosed p (clearingInEnvelope original del clears).1

/-- One conditional book at one observation. The original and remaining
    books use the same grid. The depth guard is a separate obligation. -/
structure Observation where
  ticks : List Nat
  before : Book
  after : Book
  k : Nat
  low : Nat
  high : Nat
  price : Nat
  bounds : Enclosed ticks before k low high
  deletion : Deletion before after k
  clears : Clears ticks after price

theorem Observation.bound (o : Observation) : o.low ≤ o.price ∧ o.price ≤ o.high :=
  priceBounds o.bounds o.deletion o.clears

theorem passInvariant (yes no : Observation) (separation : no.high < yes.low) :
    no.price < yes.price :=
  Nat.lt_of_le_of_lt no.bound.2 (Nat.lt_of_lt_of_le separation yes.bound.1)

theorem failInvariant (yes no : Observation) (separation : yes.high < no.low) :
    yes.price < no.price :=
  passInvariant no yes separation

structure Round where
  weight : Nat
  yes : Observation
  no : Observation

/-- Use the same weights for both worlds and compare the exact numerators.
    Any rounding before the comparison needs its own margin argument. -/
def weighted (side : Round → Observation) (field : Observation → Nat) (rounds : List Round) :=
  addOver (fun r => r.weight * field (side r)) rounds

open Observation in
theorem weightedBounds (side : Round → Observation) (rounds : List Round) :
    weighted side low rounds ≤ weighted side price rounds ∧
    weighted side price rounds ≤ weighted side high rounds :=
  ⟨addOver_mono (fun r : Round => Nat.mul_le_mul_left r.weight (side r).bound.1) rounds,
   addOver_mono (fun r : Round => Nat.mul_le_mul_left r.weight (side r).bound.2) rounds⟩

open Observation in
theorem weightedSeparation (a b : Round → Observation) (rounds : List Round)
    (gap : weighted a high rounds < weighted b low rounds) :
    weighted a price rounds < weighted b price rounds :=
  Nat.lt_of_le_of_lt (weightedBounds a rounds).2
    (Nat.lt_of_lt_of_le gap (weightedBounds b rounds).1)

#print axioms removeOrders
#print axioms clearingInEnvelope
#print axioms sufficientDepth
#print axioms passInvariant
#print axioms failInvariant
#print axioms weightedSeparation

end ConditionalReward.Sensitivity
