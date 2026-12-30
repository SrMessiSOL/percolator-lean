import Std

/-!
# Conditional Reward price evidence

Research on natural-number token lots and price ticks. No on-chain arithmetic,
authority, trading or governance policy is assumed here. The first model tests
two copies of Reward's *unrounded* unit price. The second model tests a
reference from peer limit orders, before applying the protocol's own bid.
Neither counterexample concerns the ordinary unconditional Reward program.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ConditionalReward.Signal

inductive Outcome where
  | approval
  | rejection
  deriving DecidableEq, Repr

/-- One conditional sale in the rejection book. If approval wins, no units
    of this order settle. If rejection wins, its actual fill can be partial.
    The result is (executed COIN, returned COIN), before any fees. -/
def rejectionSale (result : Option Outcome) (posted scheduled : Nat) : Option (Nat × Nat) :=
  match result with
  | none => none
  | some .approval => some (0, posted)
  | some .rejection => some (min posted scheduled, posted - min posted scheduled)

/-- A mechanism that returns the losing side in full also returns any pivotal
    losing order. The statement does not value time, transaction fees or the
    ex ante risk that the order's own branch might win. -/
theorem pivotalRefund {α : Type} (rule : List α → Option Outcome) (book : List α)
    (order : α) (posted scheduled : Nat)
    (before : rule book = some .rejection) (after : rule (order :: book) = some .approval) :
    rule book ≠ rule (order :: book) ∧
    rejectionSale (rule (order :: book)) posted scheduled = some (0, posted) := by
  rw [before, after]
  exact ⟨by decide, rfl⟩

namespace Copies

/-- For each positive real bid quantity b, the unit price before receipt
    rounding is pot / (b + virt). Compare exact fractions. No bid means
    no observation, even if virtual bids alone would give a denominator. -/
def higher (pot virt x y : Nat) : Bool :=
  decide (0 < x ∧ 0 < y ∧ pot * (x + virt) < pot * (y + virt))

def signal (pot virt passBids failBids : Nat) : Option Outcome :=
  if higher pot virt passBids failBids then some .approval
  else if higher pot virt failBids passBids then some .rejection
  else none

theorem higher_iff {pot virt x y : Nat} (cash : 0 < pot) (hx : 0 < x) (hy : 0 < y) :
    higher pot virt x y = true ↔ x < y := by
  rw [higher, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, cross⟩
    by_cases lt : x < y
    · exact lt
    · have le : y + virt ≤ x + virt := by omega
      exact False.elim ((Nat.not_le_of_lt cross) (Nat.mul_le_mul_left pot le))
  · intro lt
    exact ⟨hx, hy, Nat.mul_lt_mul_of_pos_left (by omega) cash⟩

/-- Adding enough to the rejection side can reverse the decision and receive
    a complete refund for any scheduled fill, for every common virtual bid. -/
theorem reversal {pot virt p f extra : Nat} (cash : 0 < pot) (traded : 0 < f)
    (lower : f < p) (moved : p < f + extra) (scheduled : Nat) :
    signal pot virt p f = some .rejection ∧
    signal pot virt p (f + extra) = some .approval ∧
    rejectionSale (signal pot virt p (f + extra)) extra scheduled = some (0, extra) := by
  have hp : 0 < p := by omega
  have old : higher pot virt p f ≠ true :=
    fun h => (Nat.not_lt_of_ge (Nat.le_of_lt lower)) ((higher_iff cash hp traded).mp h)
  have prior : higher pot virt f p = true := (higher_iff cash traded hp).mpr lower
  have later : higher pot virt p (f + extra) = true :=
    (higher_iff cash hp (by omega)).mpr moved
  unfold signal
  rw [ite_eq_right old, ite_eq_left prior, ite_eq_left later]
  exact ⟨rfl, rfl, rfl⟩

/-- All three ratios are exact in hundredths of a quote unit per COIN.
    The 1,000 additional COIN are released in full under conditional refund. -/
theorem rewardExample :
    1200 * 100 = 50 * (1200 + 1200) ∧
    1200 * 100 = 60 * (800 + 1200) ∧
    1200 * 100 = 40 * (1800 + 1200) ∧
    signal 1200 1200 1200 800 = some .rejection ∧
    signal 1200 1200 1200 1800 = some .approval ∧
    rejectionSale (signal 1200 1200 1200 1800) 1000 1000 = some (0, 1000) := by
  decide

end Copies

namespace Peer

inductive Order where
  | bid (limit lots : Nat)
  | ask (limit lots : Nat)
  deriving Repr

/-- Source tagging must be guaranteed by the caller. An external address
    is not proof of independent economic ownership. -/
inductive Entry where
  | peer (order : Order)
  | reward (pot virt : Nat)
  deriving Repr

def peers : List Entry → List Order
  | [] => []
  | .reward _ _ :: rest => peers rest
  | .peer order :: rest => order :: peers rest

def bids (tick : Nat) : List Order → Nat
  | [] => 0
  | .bid limit lots :: rest => (if tick ≤ limit then lots else 0) + bids tick rest
  | .ask _ _ :: rest => bids tick rest

def asks (tick : Nat) : List Order → Nat
  | [] => 0
  | .ask limit lots :: rest => (if limit ≤ tick then lots else 0) + asks tick rest
  | .bid _ _ :: rest => asks tick rest

def volume (book : List Order) (tick : Nat) : Nat := min (bids tick book) (asks tick book)

/-- An experimental strict maximum over the given positive ticks.
    No tie-breaker, fallback price or assumed minimum volume. -/
def leader (grid : List Nat) (book : List Order) (p : Nat) : Bool :=
  decide (0 < p ∧ 0 < volume book p) &&
    grid.all (fun r => decide (0 < r → r ≠ p → volume book r < volume book p))

def reference (grid : List Nat) (entries : List Entry) : Option Nat :=
  grid.find? (leader grid (peers entries))

theorem reference_sound {grid : List Nat} {entries : List Entry} {p : Nat}
    (seen : reference grid entries = some p) :
    p ∈ grid ∧ 0 < p ∧ 0 < volume (peers entries) p ∧
      ∀ r ∈ grid, 0 < r → r ≠ p → volume (peers entries) r < volume (peers entries) p := by
  unfold reference at seen
  have hit := List.find?_some seen
  simp only [leader, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hit
  exact ⟨List.mem_of_find?_eq_some seen, hit.1.1, hit.1.2, hit.2⟩

theorem noCross {grid : List Nat} {entries : List Entry}
    (empty : ∀ r ∈ grid, 0 < r → volume (peers entries) r = 0) :
    reference grid entries = none := by
  cases eq : reference grid entries with
  | none => rfl
  | some p =>
    obtain ⟨member, positive, traded, _⟩ := reference_sound eq
    exact False.elim ((Nat.ne_of_gt traded) (empty p member positive))

theorem omitReward (left right : List Entry) (pot virt : Nat) :
    peers (left ++ (.reward pot virt :: right)) = peers (left ++ right) := by
  induction left with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append, peers, ih]

/-- Comparison only, without mapping missing evidence or ties to a vote. -/
def signal (grid : List Nat) (yes no : List Entry) : Option Outcome :=
  match reference grid yes, reference grid no with
  | some p, some f => if p > f then some .approval else if f > p then some .rejection else none
  | _, _ => none

/-- Inserting a protocol bid anywhere on either side cannot alter the
    comparison for fixed peer orders. Strategic changes to orders remain possible. -/
theorem protocolIndependent (grid : List Nat) (a b c d : List Entry) (q₁ v₁ q₂ v₂ : Nat) :
    signal grid (a ++ (.reward q₁ v₁ :: b)) (c ++ (.reward q₂ v₂ :: d)) =
      signal grid (a ++ b) (c ++ d) := by
  simp only [signal, reference, omitReward]

section Witness

private def ticks := [1, 2, 3, 4, 5, 6, 7, 8]
private def yes : List Entry := [.peer (.bid 5 1), .peer (.ask 5 1)]
private def no : List Entry := [.peer (.bid 6 1), .peer (.bid 4 1), .peer (.ask 6 1)]
private def extra : Entry := .peer (.ask 4 2)

/-- Every observed price is the unique positive maximum-volume tick.
    With the additional ask, tick 4 crosses two lots and tick 6 only one.
    The rejection side loses. Both lots offered on it are returned. -/
theorem bilateralExample :
    reference ticks yes = some 5 ∧ reference ticks no = some 6 ∧
    reference ticks (extra :: no) = some 4 ∧
    volume (peers (extra :: no)) 4 = 2 ∧ volume (peers (extra :: no)) 6 = 1 ∧
    signal ticks yes no = some .rejection ∧
    signal ticks yes (extra :: no) = some .approval ∧
    rejectionSale (signal ticks yes (extra :: no)) 2 2 = some (0, 2) := by
  decide

private def blurred : List Entry := .peer (.ask 4 1) :: no

/-- With the higher book on the approval side, one added lot can
    remove a previously decisive observation. Ticks 4, 5 and 6 all
    maximize volume against rejection at 5. Even comparing the extrema
    leaves the direction undecided. -/
theorem ambiguousVeto :
    signal ticks no yes = some .approval ∧
    reference ticks blurred = none ∧
    volume (peers blurred) 4 = 1 ∧
    volume (peers blurred) 5 = 1 ∧
    volume (peers blurred) 6 = 1 ∧
    ticks.all (fun p => decide (volume (peers blurred) p ≤ 1)) = true ∧
    reference ticks yes = some 5 := by decide

theorem missingEvidence :
    reference ticks [.reward 1200 1200, .peer (.ask 5 1)] = none ∧
    reference ticks [.peer (.bid 6 1), .peer (.ask 5 1)] = none ∧
    signal ticks yes [] = none := by
  decide

end Witness
end Peer
end ConditionalReward.Signal

#print axioms ConditionalReward.Signal.pivotalRefund
#print axioms ConditionalReward.Signal.Copies.reversal
#print axioms ConditionalReward.Signal.Copies.rewardExample
#print axioms ConditionalReward.Signal.Peer.reference_sound
#print axioms ConditionalReward.Signal.Peer.noCross
#print axioms ConditionalReward.Signal.Peer.protocolIndependent
#print axioms ConditionalReward.Signal.Peer.bilateralExample
#print axioms ConditionalReward.Signal.Peer.ambiguousVeto
#print axioms ConditionalReward.Signal.Peer.missingEvidence
