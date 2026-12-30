import Std

/-!
# Full execution on a fixed peer book

Only peer bids and asks enter these sums. Reward cannot supply a match.
The caller must enforce that restriction and keep the price grid and all
remaining orders fixed. Full execution concerns every submitted lot, even
those whose limits might otherwise leave them outside the cross.
-/

set_option autoImplicit false

namespace ConditionalReward.Exposure

structure Side where
  total : Nat
  eligible : Nat → Nat
  cap : ∀ p, eligible p ≤ total

def combine (a b : Side) : Side :=
  ⟨a.total + b.total, fun p => a.eligible p + b.eligible p,
    fun p => Nat.add_le_add (a.cap p) (b.cap p)⟩

def volume (bids asks : Side) (p : Nat) : Nat :=
  min (bids.eligible p) (asks.eligible p)

def Full (bids asks : Side) (p : Nat) : Prop :=
  volume bids asks p = bids.total ∧ volume bids asks p = asks.total

def Clears (grid : List Nat) (bids asks : Side) (p : Nat) : Prop :=
  p ∈ grid ∧ ∀ q ∈ grid, volume bids asks q ≤ volume bids asks p

variable {grid : List Nat} {bids asks kept extra : Side} {p prior : Nat}

/-- Removing only sellers leaves enough buyers at p for all remaining asks. -/
theorem deleteSellers (tick : p ∈ grid) (full : Full bids (combine kept extra) p) :
    Clears grid bids kept p := by
  refine ⟨tick, ?_⟩
  intro q _
  have sold := full.2
  have h₁ := kept.cap q
  have h₂ := kept.cap p
  have h₃ := extra.cap p
  simp only [volume, combine] at sold ⊢
  omega

theorem deleteBuyers (tick : p ∈ grid) (full : Full (combine kept extra) asks p) :
    Clears grid kept asks p := by
  have flipped : Full asks (combine kept extra) p := by
    unfold Full volume at full ⊢
    rw [Nat.min_comm]
    exact ⟨full.2, full.1⟩
  have h := deleteSellers tick flipped
  simpa only [Clears, volume, Nat.min_comm] using h

def uniqueAt (ticks : List Nat) (buyers sellers : Side) (t : Nat) : Bool :=
  decide (t ∈ ticks) && ticks.all (fun q =>
    decide (q ≠ t → volume buyers sellers q < volume buyers sellers t))

/-- Apply to either deletion result. Tied earlier maxima give no such guarantee. -/
theorem samePrice (earlier : uniqueAt grid bids asks prior = true)
    (remaining : Clears grid bids asks p) : p = prior := by
  simp only [uniqueAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at earlier
  by_cases eq : p = prior
  · exact eq
  · exact False.elim ((Nat.not_lt_of_ge (remaining.2 prior earlier.1))
      (earlier.2 p remaining.1 eq))

namespace Witness

def bid (limit lots : Nat) : Side :=
  ⟨lots, fun t => if t ≤ limit then lots else 0, by intro t; split <;> omega⟩

def ask (limit lots : Nat) : Side :=
  ⟨lots, fun t => if limit ≤ t then lots else 0, by intro t; split <;> omega⟩

def ticks := [4, 5, 6]
def yesBids := bid 5 3
def yesAsks := ask 5 1
def noBids := combine (bid 6 1) (bid 4 1)
def noAsks := ask 6 1
def added := ask 4 2

/-- All eligible asks cross, including the seller's entire two-lot offer.
    No assumption about priority within the tick is necessary. -/
def sellerFills (buyers others : Side) (t : Nat) : Prop :=
  added.eligible t = added.total ∧
  volume buyers (combine others added) t = others.eligible t + added.total

/-- The identical seller order fills conditionally in both books. The higher
    price switches from FAIL to PASS. An earlier FAIL ask is left unfilled. -/
theorem pairedSellerFlip :
    uniqueAt ticks yesBids yesAsks 5 = true ∧
    uniqueAt ticks noBids noAsks 6 = true ∧ (5 : Nat) < 6 ∧
    uniqueAt ticks yesBids (combine yesAsks added) 5 = true ∧
    uniqueAt ticks noBids (combine noAsks added) 4 = true ∧ (4 : Nat) < 5 ∧
    sellerFills yesBids yesAsks 5 ∧ sellerFills noBids noAsks 4 ∧
    noAsks.eligible 4 < noAsks.total := by
  unfold sellerFills
  decide

end Witness

#print axioms deleteSellers
#print axioms deleteBuyers
#print axioms samePrice
#print axioms Witness.pairedSellerFlip

end ConditionalReward.Exposure
