import Std

/-!
# Per-owner credits for a single resolved proposal

One immutable credit per owner collects their proceeds, deliveries and
refunds across all rounds. Only owners still on the finite pending list
can claim. The caller supplies a proposal number and owner, never an amount.

The initial allocation, the authenticity of the resolution, ownership of
the receiving accounts and token transfers are outside this ledger model.
-/
set_option autoImplicit false

namespace ConditionalReward.Claims

inductive Outcome where
  | pass
  | fail
  | release

structure Resolution where
  proposal : Nat
  outcome : Outcome

structure Credit where
  quoteRefund : Nat
  proceeds : Nat
  coinRefund : Nat
  delivered : Nat

def Credit.quote (c : Credit) : Nat := c.quoteRefund + c.proceeds
def Credit.coin (c : Credit) : Nat := c.coinRefund + c.delivered

structure Ledger where
  resolved : Resolution
  credit : Nat → Credit
  pending : List Nat

def available (s : Ledger) (owner : Nat) : Option Credit :=
  if owner ∈ s.pending then some (s.credit owner) else none

def claim (s : Ledger) (proposal owner : Nat) : Option (Credit × Ledger) :=
  if proposal = s.resolved.proposal ∧ owner ∈ s.pending then
    some (s.credit owner, { s with pending := s.pending.erase owner })
  else none

def total (s : Ledger) (units : Credit → Nat) : Nat :=
  (s.pending.map (fun k => units (s.credit k))).sum

private theorem permSum {a b : List Nat} (pay : Nat → Nat) (perm : a.Perm b) :
    (a.map pay).sum = (b.map pay).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

variable {s t : Ledger} {proposal owner : Nat} {paid : Credit}

structure PaidOnce (s t : Ledger) (proposal owner : Nat) (paid : Credit) : Prop where
  correctProposal : proposal = s.resolved.proposal
  unchanged : t.resolved = s.resolved
  exactCredit : available s owner = some paid
  consumed : owner ∉ t.pending
  unique : t.pending.Nodup
  other : ∀ k, k ≠ owner → available t k = available s k
  balance : ∀ units : Credit → Nat, total s units = units paid + total t units

/-- The last equality applies separately to the two tokens, and also
    separately to refunds, seller proceeds and purchased tokens. -/
theorem claim_safe (distinct : s.pending.Nodup) (ok : claim s proposal owner = some (paid, t)) :
    PaidOnce s t proposal owner paid := by
  by_cases h : proposal = s.resolved.proposal ∧ owner ∈ s.pending
  · rw [claim, ite_eq_left h] at ok
    cases ok
    have perm := List.perm_cons_erase h.2
    obtain ⟨gone, fresh⟩ := List.nodup_cons.mp (perm.nodup_iff.mp distinct)
    refine ⟨h.1, rfl, ite_eq_left h.2, gone, fresh, ?_, ?_⟩
    · intro k ne
      simp only [available, List.mem_erase_of_ne ne]
    · intro units
      have eq := permSum (fun k => units (s.credit k)) perm
      rw [List.map_cons, List.sum_cons] at eq
      exact eq
  · rw [claim, ite_eq_right h] at ok
    cases ok

/-- Any number of withdrawals from the same settlement. -/
inductive Later : Ledger → Ledger → Prop where
  | same (a : Ledger) : Later a a
  | step {a b u : Ledger} {p k : Nat} {c : Credit}
      (ok : claim a p k = some (c, b)) (tail : Later b u) : Later a u

theorem Later.retains (path : Later s t) :
    t.resolved = s.resolved ∧ t.pending ⊆ s.pending := by
  induction path with
  | same _ => exact ⟨rfl, fun _ seen => seen⟩
  | @step a _ _ p k _ ok _ ih =>
    by_cases h : p = a.resolved.proposal ∧ k ∈ a.pending
    · rw [claim, ite_eq_left h] at ok
      cases ok
      exact ⟨ih.1, fun _ seen => List.mem_of_mem_erase (ih.2 seen)⟩
    · rw [claim, ite_eq_right h] at ok
      cases ok

theorem no_replay {u : Ledger} (distinct : s.pending.Nodup)
    (ok : claim s proposal owner = some (paid, t)) (later : Later t u) (p : Nat) :
    claim u p owner = none := by
  have absent : owner ∉ u.pending := fun h => (claim_safe distinct ok).consumed (later.retains.2 h)
  simp [claim, absent]

#print axioms claim_safe
#print axioms no_replay

end ConditionalReward.Claims
