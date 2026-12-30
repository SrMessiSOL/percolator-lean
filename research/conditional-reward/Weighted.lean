import Std

/-!
# Exact paired price numerators

Each batch contributes its number of slots to both outcomes. Prices are
already observed and must lie inside a common fixed grid. Completeness
and disjointness of the schedule are separate obligations.
-/
set_option autoImplicit false
namespace ConditionalReward.Weighted

structure Batch where
  slots : Nat
  yes : Nat
  no : Nat

def duration : List Batch → Nat
  | [] => 0
  | b :: bs => b.slots + duration bs

def numerator (price : Batch → Nat) : List Batch → Nat
  | [] => 0
  | b :: bs => b.slots * price b + numerator price bs

def Inside (price : Batch → Nat) (lo hi : Nat) (bs : List Batch) : Prop :=
  ∀ b ∈ bs, 0 < b.slots ∧ lo ≤ price b ∧ price b ≤ hi

def Bounded (price : Batch → Nat) (lo hi : Nat) (bs : List Batch) : Prop :=
  duration bs * lo ≤ numerator price bs ∧ numerator price bs ≤ duration bs * hi

variable {price : Batch → Nat} {lo hi : Nat} {bs : List Batch}

theorem bounds (ok : Inside price lo hi bs) : Bounded price lo hi bs := by
  unfold Bounded
  induction bs with
  | nil => simp [duration, numerator]
  | cons b rest ih =>
    obtain ⟨_, low, high⟩ := ok b (by simp)
    obtain ⟨l, h⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    rw [duration, numerator, Nat.add_mul, Nat.add_mul]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left b.slots low) l,
      Nat.add_le_add (Nat.mul_le_mul_left b.slots high) h⟩

theorem paired (yes : Inside Batch.yes lo hi bs) (no : Inside Batch.no lo hi bs) :
    Bounded Batch.yes lo hi bs ∧ Bounded Batch.no lo hi bs :=
  ⟨bounds yes, bounds no⟩

/-- An exact weighted average can equal a grid endpoint only when every
    observed price on that side equals it. This uses strictly positive
    batch durations, including for the observation singled out here. -/
theorem endpoint (ok : Inside price lo hi bs) (b : Batch) (mem : b ∈ bs) :
    (numerator price bs = duration bs * lo → price b = lo) ∧
    (numerator price bs = duration bs * hi → price b = hi) := by
  induction bs with
  | nil => simp at mem
  | cons x rest ih =>
    obtain ⟨positive, low, high⟩ := ok x (by simp)
    have tail : Inside price lo hi rest := fun y hy => ok y (List.mem_cons_of_mem _ hy)
    obtain ⟨l, h⟩ := bounds tail
    have lower := Nat.mul_le_mul_left x.slots low
    have upper := Nat.mul_le_mul_left x.slots high
    rw [duration, numerator, Nat.add_mul, Nat.add_mul]
    rcases List.mem_cons.mp mem with same | later
    · subst b
      constructor
      · intro reached
        by_cases above : lo < price x
        · have := Nat.mul_lt_mul_of_pos_left above positive
          omega
        · omega
      · intro reached
        by_cases below : price x < hi
        · have := Nat.mul_lt_mul_of_pos_left below positive
          omega
        · omega
    · obtain ⟨bottom, top⟩ := ih tail later
      exact ⟨fun eq => bottom (by omega), fun eq => top (by omega)⟩

theorem width (ok : Inside price lo hi bs)
    (timeBound : duration bs < 2^64) (tickBound : hi < 2^64) :
    numerator price bs < 2^128 := by
  calc
    numerator price bs ≤ duration bs * hi := (bounds ok).2
    _ ≤ 2^64 * hi := Nat.mul_le_mul_right hi (Nat.le_of_lt timeBound)
    _ < 2^64 * 2^64 := Nat.mul_lt_mul_of_pos_left tickBound (by decide)
    _ = 2^128 := by decide

theorem paired_width (yes : Inside Batch.yes lo hi bs) (no : Inside Batch.no lo hi bs)
    (timeBound : duration bs < 2^64) (tickBound : hi < 2^64) :
    numerator Batch.yes bs < 2^128 ∧ numerator Batch.no bs < 2^128 :=
  ⟨width yes timeBound tickBound, width no timeBound tickBound⟩

private def exampleBatches : List Batch := [⟨1, 8, 2⟩, ⟨1, 8, 3⟩]

/-- For grid endpoints 2 and 8, early integer division puts the second
    outcome at 2 although its exact average is 5/2. The first is at 8
    throughout, so the rounded pair falsely appears maximal. -/
theorem premature_floor :
    duration exampleBatches = 2 ∧
    numerator Batch.yes exampleBatches = duration exampleBatches * 8 ∧
    duration exampleBatches * 2 < numerator Batch.no exampleBatches ∧
    numerator Batch.no exampleBatches / duration exampleBatches = 2 := by decide

#print axioms paired
#print axioms endpoint
#print axioms paired_width
#print axioms premature_floor
end ConditionalReward.Weighted
