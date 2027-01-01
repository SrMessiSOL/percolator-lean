import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Program

/-! # Opening a challenge (21)

The proposal, its parent decision and the Incentives clock are read through
the guarded query. After that observation a challenge must use the whole
reserved budget, start at the current slot and end strictly before expiry.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.GovernanceStart
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Challenge.Start
open Percolator.Incentives (GovProposal PROPOSAL)
open Percolator.GovernanceModule (VETO)

abbrev Call := Attempt dispatch 21 count

def Observed (d : Call) (v : Challenge.Grant) : Prop :=
  d.metas.length = count ∧ d.Distinct ∧
  (∀ p ∈ (Challenge.start d.c.slot).specs, p.2.Sat d.inputs p.1) ∧
  (Challenge.start d.c.slot).read.eval d.inputs = .ok v

def Timely (v : Challenge.Grant) (slot : UInt64) : Prop :=
  0 < v.held ∧ v.stop.toNat = slot.toNat + v.period.toNat ∧ v.stop < v.limit

def Allowed (d : Call) : Prop :=
  1 ≤ d.ix.size ∧ ∃ v, Observed d v ∧ Timely v d.c.slot

/-- The child gets the held quote and the original virtual demand. The parent
    loses the hold and is marked used. The veto proposal is locked. -/
def Started (d : Call) : Prop :=
  d.calls = [] ∧ ∃ v, Observed d v ∧ Timely v d.c.slot ∧
    WroteBut d.c d.committed d.pid
      [(d.key decision, (Opening.initSession v.termsKey v.configKey v.proposalKey v.parent
        v.number d.c.slot v.stop v.limit v.held 0 v.virtual 0).words),
       (d.key original, [(Session.vetoHeldOff, 0), (Session.usedOff, 1)]),
       (d.key proposal, (GovProposal.set [.word0 PROPOSAL 0 VETO v.targetKind 2]).words)] []

def OnlyIf : Prop := Attempt.Exactly dispatch 21 count ∧ ∀ d : Call, d.ok → Allowed d
def Works : Prop := ∀ d : Call, Allowed d → d.ok
def Effect : Prop := ∀ d : Call, d.ok → Started d
def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.GovernanceStart
