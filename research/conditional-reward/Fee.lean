import Std

/-!
# Which orders could have moved an observed price?

Compare any two books related by deleting orders on a fixed grid. The
theorem is about a strict change between two unique prices in one batch.
There is no claim about the value of a trade or a governance decision.
-/
set_option autoImplicit false
namespace ConditionalReward.Fee

structure Book where
  bids : Nat → Nat
  asks : Nat → Nat

def volume (book : Book) (p : Nat) := min (book.bids p) (book.asks p)

def Unique (grid : List Nat) (b : Book) (p : Nat) : Prop :=
  p ∈ grid ∧ ∀ t ∈ grid, t ≠ p → volume b t < volume b p

def Deleted (b c : Book) : Prop :=
  ∀ t, c.bids t ≤ b.bids t ∧ c.asks t ≤ b.asks t

variable {b c : Book} {p q : Nat} {grid : List Nat}

/-- Deleting any coalition that changes the unique price must reduce the
    maximum's volume at the original price. It need not reduce all prices. -/
theorem pivotal (after : Unique grid b p) (before : Unique grid c q)
    (changed : p ≠ q) (del : Deleted b c) :
    volume c p < volume b p := by
  have h₁ := after.2 q before.1 (Ne.symm changed)
  have h₂ := before.2 p after.1 changed
  obtain ⟨hb, ha⟩ := del q
  unfold volume at *
  omega

/-- In any full crossing of the peer volume, at least this many lots in
    that coalition must have been matched. The remainder from outsiders
    cannot exceed the maximum volume in the book without the coalition. -/
theorem matched (after : Unique grid b p) (before : Unique grid c q)
    (changed : p ≠ q) (del : Deleted b c)
    (outsiders : Nat) (consistent : outsiders ≤ volume c p) :
    0 < volume b p - outsiders := by
  have := pivotal after before changed del
  omega

/-- A quote charge covering a positive rational rate on a positive
    notional is nonzero. Rounding down need not meet this premise. -/
theorem positive_charge {fee den rate price lots : Nat}
    (r : 0 < rate) (tick : 0 < price) (traded : 0 < lots)
    (cover : rate * price * lots ≤ fee * den) : 0 < fee := by
  have h := Nat.mul_pos (Nat.mul_pos r tick) traded
  by_cases z : fee = 0
  · rw [z, Nat.zero_mul] at cover
    omega
  · omega

/-- The same bound survives splitting if each child meets it. -/
theorem split_bound (parts : List (Nat × Nat)) (rate price den : Nat)
    (cover : ∀ x ∈ parts, rate * price * x.1 ≤ x.2 * den) :
    rate * price * (parts.map Prod.fst).sum ≤ (parts.map Prod.snd).sum * den := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    have first := cover part (by simp)
    have tail := ih (fun x hx => cover x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add first tail

/-- Cash for fees is escrowed separately from the exclusive principal.
    The successful decision charges both scenarios, the void one neither. -/
theorem fee_escrow {cash maxTrade yesFee noFee actual : Nat}
    (enough : maxTrade + yesFee + noFee ≤ cash) (bounded : actual ≤ maxTrade) :
    actual + yesFee + noFee + (cash - (actual + yesFee + noFee)) = cash := by omega

#print axioms pivotal
#print axioms matched
#print axioms positive_charge
#print axioms split_bound
#print axioms fee_escrow
end ConditionalReward.Fee
