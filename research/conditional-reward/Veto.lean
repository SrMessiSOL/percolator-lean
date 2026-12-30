import Std

/-!
# A pre-funded proposal and its veto

One serialized reservation starts with net available Reward fees. The supplied
deadline is the apply deadline for an unscheduled approval or the activation
boundary for a scheduled one. Authentication, scheduling and the computation
of that boundary are external. A veto input is the final adjudicated verdict,
not an individual attempt. Keeping an approval never executes it by itself.
-/
set_option autoImplicit false
namespace ConditionalReward.Veto

structure Target where
  realm : Nat
  address : Nat
  number : Nat
  deriving DecidableEq

structure Plan where
  target : Target
  proposal : Nat
  veto : Nat

inductive Verdict where
  | pass (cost : Nat)
  | fail (cost : Nat)
  | noSignal

def spent : Verdict → Nat
  | .pass n | .fail n => n
  | .noSignal => 0

inductive Effect where
  | rejected
  | cancelled
  | unchanged

def effect : Verdict → Effect
  | .pass _ => .cancelled
  | _ => .unchanged

inductive Stage where
  | idle
  | voting (plan : Plan)
  | pending (target : Target) (deadline cap : Nat)
  | decided (target : Target) (deadline unused : Nat) (result : Effect)
  | closed (target : Target) (result : Effect)

structure Pot where
  free : Nat
  stage : Stage

def locked : Stage → Nat
  | .voting p => p.proposal + p.veto
  | .pending _ _ n | .decided _ _ n _ => n
  | _ => 0

def total (s : Pot) := s.free + locked s.stage

def reserve (s : Pot) (p : Plan) : Option Pot :=
  match s.stage with
  | .idle =>
    if p.proposal + p.veto ≤ s.free then
      some ⟨s.free - (p.proposal + p.veto), .voting p⟩
    else none
  | _ => none

def resolve (s : Pot) (d : Verdict) (deadline : Nat) : Option Pot :=
  match s.stage with
  | .voting p =>
    if spent d ≤ p.proposal then
      let rest := s.free + (p.proposal - spent d)
      match d with
      | .pass _ => some ⟨rest, .pending p.target deadline p.veto⟩
      | _ => some ⟨rest + p.veto, .closed p.target .rejected⟩
    else none
  | _ => none

def deliver (s : Pot) (ref : Target) (slot : Nat) (d : Verdict) : Option Pot :=
  match s.stage with
  | .pending k deadline cap =>
    if ref = k ∧ slot < deadline ∧ spent d ≤ cap then
      some ⟨s.free, .decided k deadline (cap - spent d) (effect d)⟩
    else none
  | _ => none

def expire (s : Pot) (now : Nat) : Option Pot :=
  match s.stage with
  | .pending k deadline cap =>
    if deadline ≤ now then some ⟨s.free + cap, .closed k .unchanged⟩ else none
  | .decided k deadline unused result =>
    if deadline ≤ now then some ⟨s.free + unused, .closed k result⟩ else none
  | _ => none

variable {cash free deadline slot cap cost : Nat} {k ref : Target} {p : Plan}
  {t : Pot} {d : Verdict}

theorem reserved (ok : reserve ⟨cash, .idle⟩ p = some t) (other : Plan) :
    p.proposal + p.veto ≤ cash ∧ total t = cash ∧ reserve t other = none := by
  by_cases h : p.proposal + p.veto ≤ cash
  · rw [reserve, ite_eq_left h] at ok
    cases ok
    exact ⟨h, Nat.sub_add_cancel h, rfl⟩
  · rw [reserve, ite_eq_right h] at ok
    cases ok

/-- The entire veto budget survives even a full-cost approval. -/
theorem approved (h : cost ≤ p.proposal) (start untilSlot : Nat) :
    resolve ⟨start, .voting p⟩ (.pass cost) untilSlot =
      some ⟨start + (p.proposal - cost), .pending p.target untilSlot p.veto⟩ ∧
    start + (p.proposal + p.veto) = start + (p.proposal - cost) + p.veto + cost := by
  exact ⟨by simp [resolve, spent, h], by omega⟩

theorem bound_to_pending (ok : deliver ⟨free, .pending k deadline cap⟩ ref slot d = some t) :
    ref.realm = k.realm ∧ ref.address = k.address ∧ ref.number = k.number ∧
    slot < deadline ∧ spent d ≤ cap ∧ total t + spent d = free + cap ∧
    t.stage = .decided k deadline (cap - spent d) (effect d) ∧
    (effect d = .cancelled ↔ ∃ n, d = .pass n) := by
  dsimp only [deliver] at ok
  by_cases h : ref = k ∧ slot < deadline ∧ spent d ≤ cap
  · rw [ite_eq_left h] at ok
    cases ok
    obtain ⟨rfl, timely, enough⟩ := h
    refine ⟨rfl, rfl, rfl, timely, enough, ?_, rfl, ?_⟩
    · dsimp only [total, locked]
      omega
    · cases d <;> simp [effect]
  · rw [ite_eq_right h] at ok
    cases ok

/-- A void proposal refunds both budgets. A void veto keeps the approval
    and spends nothing. The trader side of either void uses the empty
    settlement plan (full refunds in Budget.empty_returns). -/
theorem no_signal (timely : slot < deadline) (start : Nat) (plan : Plan) :
    resolve ⟨start, .voting plan⟩ .noSignal deadline =
      some ⟨start + plan.proposal + plan.veto, .closed plan.target .rejected⟩ ∧
    deliver ⟨free, .pending k deadline cap⟩ k slot .noSignal =
      some ⟨free, .decided k deadline cap .unchanged⟩ := by
  simp [resolve, deliver, timely, spent, effect]

theorem expiry (ready : deadline ≤ slot) (result : Effect) :
    expire ⟨free, .pending k deadline cap⟩ slot =
      some ⟨free + cap, .closed k .unchanged⟩ ∧
    expire ⟨free, .decided k deadline cap result⟩ slot =
      some ⟨free + cap, .closed k result⟩ ∧
    expire ⟨free + cap, .closed k result⟩ slot = none := by
  simp [expire, ready]

/-- Both outcomes can be paid from the same initial allocation, even
    without a single new fee. The unspent balance returns exactly once. -/
theorem no_new_fees {vetoCost : Nat} (funded : p.proposal + p.veto ≤ cash)
    (proposalBound : cost ≤ p.proposal) (vetoBound : vetoCost ≤ p.veto) :
    cash - (p.proposal + p.veto) + (p.proposal - cost) +
      (p.veto - vetoCost) + cost + vetoCost = cash := by omega

#print axioms reserved
#print axioms bound_to_pending
#print axioms no_signal
#print axioms expiry
#print axioms no_new_fees
end ConditionalReward.Veto
