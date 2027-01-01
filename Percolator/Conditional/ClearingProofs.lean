import Percolator.Conditional.Impl.Book

/-!
# The lowest tick with maximal external volume

At tick i, bids from i through 7 face asks from 0 through i. The
unconditional statement uses the same UInt64 sums as the on-chain scan.
A bound on each side's total suffices to lift every prefix to natural
numbers. The bound is not a claim about how a book was constructed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Percolator.Conditional.ClearingProofs

/-- Use all eight levels in the same summation order as clear. -/
private def cumulative {α : Type} [Add α] (a b c d e f g h : α) : Nat → α
  | 0 => a
  | 1 => a + b
  | 2 => a + b + c
  | 3 => a + b + c + d
  | 4 => a + b + c + d + e
  | 5 => a + b + c + d + e + f
  | 6 => a + b + c + d + e + f + g
  | _ + 7 => a + b + c + d + e + f + g + h

def bidWord (d : Depth) (i : Nat) : UInt64 :=
  cumulative d.bid7 d.bid6 d.bid5 d.bid4 d.bid3 d.bid2 d.bid1 d.bid0 (7 - i)

def askWord (d : Depth) (i : Nat) : UInt64 :=
  cumulative d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 d.ask5 d.ask6 d.ask7 i

def wordVolume (d : Depth) (i : Nat) : Nat :=
  (Depth.cross (bidWord d i) (askWord d i)).toNat

def demand (d : Depth) (i : Nat) : Nat :=
  cumulative d.bid7.toNat d.bid6.toNat d.bid5.toNat d.bid4.toNat
    d.bid3.toNat d.bid2.toNat d.bid1.toNat d.bid0.toNat (7 - i)

def supply (d : Depth) (i : Nat) : Nat :=
  cumulative d.ask0.toNat d.ask1.toNat d.ask2.toNat d.ask3.toNat
    d.ask4.toNat d.ask5.toNat d.ask6.toNat d.ask7.toNat i

def matched (d : Depth) (i : Nat) : Nat := Nat.min (demand d i) (supply d i)

/-- Invariant after visiting all ticks from 0 to last, inclusive. -/
structure Best (score offers : Nat → Nat) (last : Nat) (r : Clearing) : Prop where
  inside : r.tick.toNat ≤ last
  volume : r.volume.toNat = score r.tick.toNat
  offered : r.supply.toNat = offers r.tick.toNat
  maximum : ∀ i ≤ last, score i ≤ r.volume.toNat
  lowest : ∀ i ≤ last, score i = r.volume.toNat → r.tick.toNat ≤ i

private def leader (d : Depth) : Clearing :=
  ⟨0, Depth.cross (bidWord d 0) (askWord d 0), askWord d 0⟩

private abbrev WordBest (d : Depth) := Best (wordVolume d) (fun i => (askWord d i).toNat)

private theorem start (d : Depth) : WordBest d 0 (leader d) := by
  refine ⟨Nat.le_refl _, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have zero : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  · intro i _ _
    exact Nat.zero_le i

private theorem visit {d : Depth} {n : Nat} {r : Clearing} (p : WordBest d n r)
    (t : UInt64) (right : t.toNat = n + 1) :
    WordBest d (n + 1) (Depth.visit r t (bidWord d (n + 1)) (askWord d (n + 1))) := by
  by_cases high : r.volume < Depth.cross (bidWord d (n + 1)) (askWord d (n + 1))
  · have better : r.volume.toNat < wordVolume d (n + 1) := UInt64.lt_iff_toNat_lt.mp high
    have improved : Depth.visit r t (bidWord d (n + 1)) (askWord d (n + 1)) =
        ⟨t, Depth.cross (bidWord d (n + 1)) (askWord d (n + 1)), askWord d (n + 1)⟩ := by
      simp [Depth.visit, Depth.pick, high]
    rw [improved]
    refine ⟨Nat.le_of_eq right, ?_, ?_, ?_, ?_⟩
    · change wordVolume d (n + 1) = wordVolume d t.toNat
      rw [right]
    · change (askWord d (n + 1)).toNat = (askWord d t.toNat).toNat
      rw [right]
    · intro i hi
      by_cases last : i = n + 1
      · subst i
        exact Nat.le_refl _
      · exact Nat.le_trans (p.maximum i (by omega)) (Nat.le_of_lt better)
    · intro i hi tie
      by_cases last : i = n + 1
      · exact Nat.le_of_eq (right.trans last.symm)
      · have smaller := p.maximum i (by omega)
        rw [tie] at smaller
        exact False.elim (Nat.not_lt_of_ge smaller better)
  · have behind : wordVolume d (n + 1) ≤ r.volume.toNat :=
      Nat.le_of_not_lt fun lt => high (UInt64.lt_iff_toNat_lt.mpr lt)
    have keep : Depth.visit r t (bidWord d (n + 1)) (askWord d (n + 1)) = r := by
      simp [Depth.visit, Depth.pick, high]
    rw [keep]
    refine ⟨Nat.le_trans p.inside (Nat.le_succ n), p.volume, p.offered, ?_, ?_⟩
    · intro i hi
      by_cases last : i = n + 1
      · subst i
        exact behind
      · exact p.maximum i (by omega)
    · intro i hi tie
      by_cases last : i = n + 1
      · subst i
        exact Nat.le_trans p.inside (Nat.le_succ n)
      · exact p.lowest i (by omega) tie

/-- The unrolled scan in Book.lean is definitionally these seven visits. -/
theorem clear_words (d : Depth) :
    Best (wordVolume d) (fun i => (askWord d i).toNat) 7 (clear d) := by
  have s1 := visit (start d) 1 rfl
  have s2 := visit s1 2 rfl
  have s3 := visit s2 3 rfl
  have s4 := visit s3 4 rfl
  have s5 := visit s4 5 rfl
  have s6 := visit s5 6 rfl
  exact visit s6 7 rfl

/-- A completely flat zero book still has a deterministic tick. Whether
    it supplies a signal is checked separately by the minimum depth rule. -/
theorem zero_tick (d : Depth) (zero : (clear d).volume = 0) : (clear d).tick = 0 := by
  have p := clear_words d
  have tie : wordVolume d 0 = (clear d).volume.toNat :=
    Nat.le_antisymm (p.maximum 0 (by decide)) (by rw [zero]; exact Nat.zero_le _)
  exact UInt64.toNat_inj.mp (Nat.le_antisymm (p.lowest 0 (by decide) tie) (Nat.zero_le _))

private theorem extend_sum (x y : UInt64) {n : Nat} (old : x.toNat = n)
    (fits : n + y.toNat < 2 ^ 64) : (x + y).toNat = n + y.toNat := by
  rw [UInt64.toNat_add, old, Nat.mod_eq_of_lt fits]

private theorem cumulative_exact (a b c d e f g h : UInt64)
    (fits : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat < 2 ^ 64)
    (n : Nat) :
    (cumulative a b c d e f g h n).toNat =
      cumulative a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat n := by
  have ab := extend_sum a b rfl (by omega)
  have abc := extend_sum _ c ab (by omega)
  have abcd := extend_sum _ d abc (by omega)
  have abcde := extend_sum _ e abcd (by omega)
  have abcdef := extend_sum _ f abcde (by omega)
  have abcdefg := extend_sum _ g abcdef (by omega)
  have abcdefgh := extend_sum _ h abcdefg fits
  match n with
  | 0 => rfl
  | 1 => exact ab
  | 2 => exact abc
  | 3 => exact abcd
  | 4 => exact abcde
  | 5 => exact abcdef
  | 6 => exact abcdefg
  | _ + 7 => exact abcdefgh

theorem bids_exact (d : Depth) (fits : demand d 0 < 2 ^ 64) (i : Nat) :
    (bidWord d i).toNat = demand d i :=
  cumulative_exact d.bid7 d.bid6 d.bid5 d.bid4 d.bid3 d.bid2 d.bid1 d.bid0 fits (7 - i)

theorem asks_exact (d : Depth) (fits : supply d 7 < 2 ^ 64) (i : Nat) :
    (askWord d i).toNat = supply d i :=
  cumulative_exact d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 d.ask5 d.ask6 d.ask7 fits i

private theorem cross_exact (a b : UInt64) :
    (Depth.cross a b).toNat = Nat.min a.toNat b.toNat := by
  unfold Depth.cross
  split
  · next lt => exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))).symm
  · next ge => exact (Nat.min_eq_right (Nat.le_of_not_lt fun lt =>
      ge (UInt64.lt_iff_toNat_lt.mpr lt))).symm

/-- With room for the two whole sides, the actual tick is the first
    maximizer of min(demand, supply) over all eight prices. -/
theorem clear_exact (d : Depth) (bids : demand d 0 < 2 ^ 64) (asks : supply d 7 < 2 ^ 64) :
    Best (matched d) (supply d) 7 (clear d) := by
  have scores : wordVolume d = matched d := by
    funext i
    rw [wordVolume, matched, cross_exact, bids_exact d bids, asks_exact d asks]
  have offers : (fun i => (askWord d i).toNat) = supply d := funext (asks_exact d asks)
  rw [← scores, ← offers]
  exact clear_words d

#print axioms clear_words
#print axioms zero_tick
#print axioms clear_exact

end Percolator.Conditional.ClearingProofs
