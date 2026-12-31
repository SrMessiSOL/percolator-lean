import Percolator.Conditional.Program

/-! # The verdict computed by op 22

All amounts in the comparison are integer sums weighted by slots. This
page concerns the plan computed from the program's checked inputs. The
later effect of a cancellation inside Incentives requires a separate proof.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Veto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt

def total (x : Wide) : Nat := x.hi.toNat * 2^64 + x.lo.toNat

def OnGrid (s : Challenge.State) : Prop :=
  s.low.toNat + s.step.toNat * 7 < 2^64

def AtEndpoints (s : Challenge.State) (p : Close.Evidence) : Prop :=
  total p.yes = (s.low.toNat + s.step.toNat * 7) * s.slots.toNat ∧
  total p.no = s.low.toNat * s.slots.toNat

def Stronger (s : Challenge.State) : Prop :=
  total s.market.prices.no < total s.market.prices.yes ∧
  total s.approval.yes * total s.market.prices.no <
    total s.market.prices.yes * total s.approval.no

def Revoke (s : Challenge.State) : Prop :=
  Stronger s ∨ ((s.exception = 1 ∧ AtEndpoints s s.approval) ∧ AtEndpoints s s.market.prices)

def Valid (s : Challenge.State) (slot : UInt64) : Prop :=
  slot < s.clock.slotLimit ∧ s.market.batches ≤ s.market.created ∧ s.market.gap = 0

/-- No tie exception in strict mode. The experiment checks both worlds
    of both rounds against the entire period at the extreme ticks. -/
def Comparison : Prop := ∀ s, OnGrid s → (Challenge.wins s = true ↔ Revoke s)

/-- Delivery needs a live, decisive veto and a scheduled original action.
    Expiry includes a replacement, whose effective deadline is zero. -/
def Outcome (s : Challenge.State) (slot : UInt64) (r : Close.Result) : Prop :=
  (r.outcome = 1 ↔ Valid s slot ∧ Revoke s) ∧
  (Challenge.deliver r.outcome s.clock.scheduled = true ↔
    (Valid s slot ∧ Revoke s) ∧ s.clock.scheduled = true) ∧
  (¬ Valid s slot → r.outcome = 3 ∧ r.spend = 0 ∧ r.burn = 0) ∧
  (s.clock.slotLimit ≤ slot → r.held = 0 ∧
    r.remaining.toNat = s.market.available.toNat + s.market.budget.toNat + s.market.veto.toNat)

def Decision : Prop := ∀ (sig : PdaSigner (Fin Challenge.Finish.count)) (s : Challenge.State)
    (slot : UInt64) (r : Close.Result), OnGrid s →
    ((Challenge.finish sig slot).compute s slot).eval = .ok r → Outcome s slot r

end Percolator.Conditional.Audit.Veto
