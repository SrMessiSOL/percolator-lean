import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Program

/-! # Returning unused quote to Reward

Op 23 returns an unused veto budget. Op 25 returns the unspent
remainder of a veto. The two use different reads of the proposal clock.
These promises start from those guarded reads. They cover when a
positive hold can move, which accounts are changed, and how much
becomes free. They do not assume a successful posting or a token CPI.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Release
open LeanSVM LeanSVM.Verify

abbrev Unused := Attempt dispatch 23 Challenge.Unused.count
abbrev Remainder := Attempt dispatch 25 Challenge.Remainder.count
abbrev ReleaseHandler (n : Nat) := Handler 2 (Fin n) 1 Challenge.Hold UInt64

/-- The observation is checked by the program against the live accounts,
    including the child link on op 25. No amount is supplied by the caller. -/
def Observed {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (h : ReleaseHandler n) (v : Challenge.Hold) : Prop :=
  d.metas.length = n ∧ d.Distinct ∧
  (∀ p ∈ h.specs, p.2.Sat d.inputs p.1) ∧ h.read.eval d.inputs = .ok v

def Due (v : Challenge.Hold) (slot : UInt64) : Prop :=
  v.limit ≤ slot ∧ 0 < v.held ∧ v.free.toNat + v.held.toNat < 2^64

def Allowed {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (h : ReleaseHandler n) : Prop :=
  1 ≤ d.ix.size ∧ ∃ v, Observed d h v ∧ Due v d.c.slot

/-- Exactly two words are assigned. The decision's hold is cleared and
    Reward's rollover increases by the very same amount in natural units. -/
def Returned {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (h : ReleaseHandler n) (decision config : Fin n) : Prop :=
  d.calls = [] ∧ ∃ v free, Observed d h v ∧ Due v d.c.slot ∧
    UInt64.toNat free = v.free.toNat + v.held.toNat ∧
    WroteBut d.c d.committed d.pid
      [(d.key decision, [(Session.vetoHeldOff, 0)]),
       (d.key config, [(Percolator.Reward.Rec.Reward.rolloverOff, free)])] []

def OnlyIf : Prop :=
  Attempt.Exactly dispatch 23 Challenge.Unused.count ∧
  Attempt.Exactly dispatch 25 Challenge.Remainder.count ∧
  (∀ d : Unused, d.ok → Allowed d (Challenge.unusedHold d.c.slot)) ∧
  (∀ d : Remainder, d.ok → Allowed d (Challenge.childHold d.c.slot))

def Works : Prop :=
  (∀ d : Unused, Allowed d (Challenge.unusedHold d.c.slot) → d.ok) ∧
  (∀ d : Remainder, Allowed d (Challenge.childHold d.c.slot) → d.ok)

def Effect : Prop :=
  (∀ d : Unused, d.ok → Returned d (Challenge.unusedHold d.c.slot)
    Challenge.Unused.decision Challenge.Unused.config) ∧
  (∀ d : Remainder, d.ok → Returned d (Challenge.childHold d.c.slot)
    Challenge.Remainder.decision Challenge.Remainder.config)

def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.Release
