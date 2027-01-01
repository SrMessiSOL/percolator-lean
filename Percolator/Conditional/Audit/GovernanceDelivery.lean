import LeanSVM.Verify.CalleeDeployed
import Percolator.Conditional.Audit.GovernanceVeto

/-! # Cancellation at the distributor

The ordered CPI list is fixed by the original action, never supplied as a
veto argument. This page covers the cancellation when no token CPI precedes
it. GovernanceVeto.Delivered also covers the two-call sequence.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.GovernanceDelivery
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto

def sent (d : Call) (op : UInt8) : List (Pubkey × Bool × Bool) :=
  [(d.key inc, true, false), (d.key target, false, false)] ++
    (if op == 8 then [] else [(d.key watch, true, false)] ++
      (if op == 11 then [(d.key payer, true, false)] else []))

def Direct (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  d.ok ∧ Observed d s r ∧ r.burn = 0 ∧ r.outcome = 1 ∧ s.clock.scheduled = true

def Acceptance : Prop := ∀ (d : Call) (s : Challenge.State) (r : Close.Result),
  Direct d s r → pubkeyToBytes (d.key distributor) ∈ d.linked →
    AcceptedAll d.cpi (d.key distributor) [opcode s] (sent d (opcode s)) d.pid
      (changes d s r) d.c d.committed

end Percolator.Conditional.Audit.GovernanceDelivery
