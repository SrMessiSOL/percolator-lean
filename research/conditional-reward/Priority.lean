import Fee

/-!
# Clearing tied peer books with a fixed tick priority

The priority function is fixed before both books are observed. Volume
comes first, then the larger rank, then the smaller tick. The last
comparison makes even a non-injective priority deterministic. A book
with no cross still needs to fail the separate positive depth test.
-/
set_option autoImplicit false
namespace ConditionalReward.Priority
open Fee (Book volume Deleted positive_charge)

def Ahead (rank : Nat → Nat) (b : Book) (p t : Nat) : Prop :=
  volume b t < volume b p ∨
    (volume b t = volume b p ∧ (rank t < rank p ∨ (rank t = rank p ∧ p ≤ t)))

instance (rank : Nat → Nat) (b : Book) (p t : Nat) :
    Decidable (Ahead rank b p t) := by
  unfold Ahead
  infer_instance

def Selected (grid : List Nat) (rank : Nat → Nat) (b : Book) (p : Nat) : Prop :=
  p ∈ grid ∧ ∀ t ∈ grid, Ahead rank b p t

variable {b c : Book} {p q t : Nat} {grid : List Nat} {rank : Nat → Nat}

private theorem self_ahead (r : Nat → Nat) (book : Book) (x : Nat) : Ahead r book x x :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.le_refl _⟩⟩

private theorem reverse_ahead (h : ¬ Ahead rank b p q) : Ahead rank b q p := by
  unfold Ahead at h ⊢
  omega

private theorem trans_ahead (one : Ahead rank b p q) (two : Ahead rank b q t) :
    Ahead rank b p t := by
  unfold Ahead at one two ⊢
  omega

/-- The head argument makes the input grid nonempty. -/
def best (r : Nat → Nat) (book : Book) : Nat → List Nat → Nat
  | x, [] => x
  | x, y :: ys =>
    let z := best r book y ys
    if Ahead r book x z then x else z

theorem best_selected (r : Nat → Nat) (book : Book) (x : Nat) (xs : List Nat) :
    Selected (x :: xs) r book (best r book x xs) := by
  induction xs generalizing x with
  | nil =>
    rw [best]
    refine ⟨by simp, ?_⟩
    intro t ht
    have eq : t = x := by simpa using ht
    subst t
    exact self_ahead _ _ _
  | cons y ys ih =>
    let z := best r book y ys
    have hz : Selected (y :: ys) r book z := ih y
    rw [best]
    change Selected (x :: y :: ys) r book (if Ahead r book x z then x else z)
    split
    · rename_i wins
      refine ⟨by simp, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with eq | tail
      · subst t
        exact self_ahead _ _ _
      · exact trans_ahead wins (hz.2 t tail)
    · rename_i loses
      refine ⟨List.mem_cons.mpr (Or.inr hz.1), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with eq | tail
      · subst t
        exact reverse_ahead loses
      · exact hz.2 t tail

theorem unique (a : Selected grid rank b p) (d : Selected grid rank b q) : p = q := by
  have one := a.2 q d.1
  have two := d.2 p a.1
  unfold Ahead at one two
  omega

theorem lowest (a : Selected grid (fun _ => 0) b p) (member : q ∈ grid)
    (tied : volume b p = volume b q) : p ≤ q := by
  have h := a.2 q member
  dsimp only [Ahead] at h
  omega

theorem highest (a : Selected grid (fun x => x) b p) (member : q ∈ grid)
    (tied : volume b p = volume b q) : q ≤ p := by
  have h := a.2 q member
  dsimp only [Ahead] at h
  omega

theorem pointwise (del : Deleted b c) (tick : Nat) : volume c tick ≤ volume b tick := by
  obtain ⟨bids, asks⟩ := del tick
  unfold volume
  omega

theorem max_depth (after : Selected grid rank b p) (before : Selected grid rank c q)
    (del : Deleted b c) : volume c q ≤ volume b p := by
  have previous := pointwise del q
  have better := after.2 q before.1
  unfold Ahead at better
  omega

/-- Adding accepted orders cannot erase a previously sufficient crossing.
    This does not cover withdrawals, missed batches or missed delivery. -/
theorem depth_preserved (x : Nat) (xs : List Nat) {minimum : Nat}
    (del : Deleted b c) (old : minimum ≤ volume c (best rank c x xs)) :
    minimum ≤ volume b (best rank b x xs) :=
  Nat.le_trans old (max_depth (best_selected rank b x xs) (best_selected rank c x xs) del)

/-- The old selected tick survives unless the new selected tick gained
    volume. The same fixed priority is essential on both sides. -/
theorem pivotal (after : Selected grid rank b p) (before : Selected grid rank c q)
    (changed : p ≠ q) (del : Deleted b c) : volume c p < volume b p := by
  have one := after.2 q before.1
  have two := before.2 p after.1
  have previous := pointwise del q
  unfold Ahead at one two
  omega

theorem eligible_loss (after : Selected grid rank b p) (before : Selected grid rank c q)
    (changed : p ≠ q) (del : Deleted b c) :
    0 < (b.bids p - c.bids p) + (b.asks p - c.asks p) := by
  have decreased := pivotal after before changed del
  unfold volume at decreased
  omega

theorem coalition_pays (after : Selected grid rank b p) (before : Selected grid rank c q)
    (changed : p ≠ q) (del : Deleted b c)
    {rate den fee : Nat} (r : 0 < rate) (tick : 0 < p)
    (cover : rate * p * ((b.bids p - c.bids p) + (b.asks p - c.asks p)) ≤ fee * den) :
    0 < fee :=
  positive_charge r tick (eligible_loss after before changed del) cover

#print axioms best_selected
#print axioms unique
#print axioms lowest
#print axioms highest
#print axioms depth_preserved
#print axioms pivotal
#print axioms coalition_pays
end ConditionalReward.Priority
