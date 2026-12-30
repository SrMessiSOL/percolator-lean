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

/-- The only difference between the two ceiling experiments. Each
    pair uses its own slot count and the same endpoints. -/
def AtLimits (lo hi slots yes no : Nat) : Prop :=
  yes = hi * slots ∧ no = lo * slots

def Relaxed (lo hi aSlots bSlots p f v k : Nat) : Prop :=
  Strength.Stronger p f v k ∨
    (AtLimits lo hi aSlots p f ∧ AtLimits lo hi bSlots v k)

theorem ceiling_difference {lo hi aSlots bSlots p f v k : Nat} :
    (Relaxed lo hi aSlots bSlots p f v k ∧ ¬Strength.Stronger p f v k) ↔
    AtLimits lo hi aSlots p f ∧ AtLimits lo hi bSlots v k := by
  constructor
  · rintro ⟨h | h, old⟩
    · exact False.elim (old h)
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h
    have same : hi * aSlots * (lo * bSlots) = hi * bSlots * (lo * aSlots) := by ac_rfl
    intro win
    have impossible := win.2
    rw [same] at impossible
    exact Nat.lt_irrefl _ impossible

/-- At the deadline no positive verdict can still be delivered.
    A pending veto releases its balance once, leaving the action in force.
    A still-open original uses the no-signal transition. -/
theorem late_release {slot deadline : Nat} (late : deadline ≤ slot) (cash cap : Nat)
    (plan : Plan) (d : Verdict) :
    deliver ⟨cash, .pending plan.target deadline cap⟩ plan.target slot d = none ∧
    expire ⟨cash, .pending plan.target deadline cap⟩ slot =
      some ⟨cash + cap, .closed plan.target .unchanged⟩ ∧
    expire ⟨cash + cap, .closed plan.target .unchanged⟩ slot = none ∧
    resolve ⟨cash, .voting plan⟩ (if slot < deadline then d else .noSignal) deadline =
      some ⟨cash + plan.proposal + plan.veto, .closed plan.target .rejected⟩ := by
  have closed := Nat.not_lt_of_ge late
  simp [deliver, expire, resolve, closed, late, spent]

#print axioms ceiling_difference
#print axioms late_release
#print axioms cancels_iff
#print axioms weak_keeps
#print axioms missing
#print axioms delivered
#print axioms ceiling
end ConditionalReward.Decision
