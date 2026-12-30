import Strength
import Veto

/-!
# Revoking a named approval using a paired price comparison

A previous PASS fixes both prices and the target. Gross Reward spending
in each world is supplied by the matched plan. The coverage check has
already excluded missing prices. A weak but valid veto executes KEEP.
The optional boundary experiment is separate from this strict proof.
-/
set_option autoImplicit false
namespace ConditionalReward.Decision
open Veto

structure Approval where
  target : Target
  yes : Nat
  no : Nat
  positive : 0 < no
  passed : no < yes

def verdict (a : Approval) (quotes : Option (Nat × Nat)) (revCost keepCost : Nat) : Verdict :=
  match Strength.comparePairs (some (a.yes, a.no)) quotes with
  | some true => .pass revCost
  | some false => .fail keepCost
  | none => .noSignal

variable {a : Approval} {rev keep revCost keepCost : Nat}

theorem cancels_iff :
    effect (verdict a (some (rev, keep)) revCost keepCost) = .cancelled ↔
      0 < keep ∧ keep < rev ∧ a.yes * keep < rev * a.no := by
  have hp := a.positive
  have passed := a.passed
  have valid : 0 < a.yes := by omega
  have eq : effect (verdict a (some (rev, keep)) revCost keepCost) = .cancelled ↔
      Strength.comparePairs (some (a.yes, a.no)) (some (rev, keep)) = some true := by
    unfold verdict
    cases Strength.comparePairs (some (a.yes, a.no)) (some (rev, keep)) with
    | none => simp [effect]
    | some b => cases b <;> simp [effect]
  rw [eq, Strength.valid_iff]
  unfold Strength.Stronger
  omega

theorem weak_keeps (r : 0 < rev) (k : 0 < keep)
    (weak : rev * a.no ≤ a.yes * keep) :
    verdict a (some (rev, keep)) revCost keepCost = .fail keepCost := by
  have hp := a.positive
  have hy := a.passed
  have y : 0 < a.yes := by omega
  have h : ¬Strength.Stronger a.yes a.no rev keep :=
    fun ok => Nat.not_lt_of_ge weak ok.2
  simp [verdict, Strength.comparePairs, r, k, y, hp, h]

theorem missing (a : Approval) (b c : Nat) :
    verdict a none b c = .noSignal ∧ spent (verdict a none b c) = 0 := by
  exact ⟨rfl, rfl⟩

/-- A successful cancellation is timely, names the same proposal, is
    charged to REVOKE, and beats the original pair. -/
theorem delivered {free cap deadline slot : Nat} {ref : Target} {out : Pot}
    (ok : deliver ⟨free, .pending a.target deadline cap⟩ ref slot
      (verdict a (some (rev, keep)) revCost keepCost) = some out)
    (cancel : effect (verdict a (some (rev, keep)) revCost keepCost) = .cancelled) :
    ref.realm = a.target.realm ∧ ref.address = a.target.address ∧
    ref.number = a.target.number ∧ slot < deadline ∧ revCost ≤ cap ∧
    total out + revCost = free + cap ∧
    0 < keep ∧ keep < rev ∧ a.yes * keep < rev * a.no := by
  obtain ⟨realm, addr, num, timely, limit, cost, _, _⟩ := bound_to_pending ok
  have strict := cancels_iff.mp cancel
  have chosen : spent (verdict a (some (rev, keep)) revCost keepCost) = revCost := by
    have hn := a.positive
    have hy := a.passed
    have chosenPrice : Strength.comparePairs (some (a.yes, a.no)) (some (rev, keep)) =
        some true := Strength.valid_iff.mpr ⟨by omega, strict.2⟩
    simp only [verdict, chosenPrice, spent]
  rw [chosen] at limit cost
  exact ⟨realm, addr, num, timely, limit, cost, strict⟩

/-- If the approved pair is already at the two endpoints, no pair on
    the same grid can strictly improve it. -/
theorem ceiling {lo hi : Nat} (top : rev ≤ hi) (bottom : lo ≤ keep) :
    ¬Strength.Stronger hi lo rev keep :=
  fun win => Nat.not_lt_of_ge (Nat.mul_le_mul top bottom) win.2

#print axioms cancels_iff
#print axioms weak_keeps
#print axioms missing
#print axioms delivered
#print axioms ceiling
end ConditionalReward.Decision
