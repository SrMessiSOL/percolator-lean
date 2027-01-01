import Percolator.Conditional.Audit.BooksTerms
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.AddTarget

/-! # Time left after a successful scheduling

Epoch boundaries are in slots from the distributor's genesis slot. Even
scheduling on the last slot of an epoch must leave a whole voting period
and one further epoch strictly before activation. These are natural-number
dates. Opening a veto on chain also requires the dates to fit in a word
and the pending action still to be the one being challenged.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.GovernanceMargin
open Percolator.Incentives

def Matched (terms : Terms) (c : IncentiveConfig) : Prop :=
  c.epochLenSlots = terms.epoch ∧ c.activationDelayEpochs = terms.delay

def Room (terms : Terms) (c : IncentiveConfig) (now pending : UInt64) : Prop :=
  1 < pending.toNat ∧
  now.toNat + terms.period.toNat + terms.epoch.toNat <
    c.genesisSlot.toNat + pending.toNat * c.epochLenSlots.toNat

def Margin : Prop := ∀ init : BooksTerms.Call, init.ok →
  (∀ d : ApplyRate, d.ok → Matched init.terms.after d.cfg.before →
    Room init.terms.after d.cfg.before d.c.slot d.cfg.after.pendingMintActivateEpoch) ∧
  (∀ d : ApplyWeight, d.ok → Matched init.terms.after d.cfg.before →
    Room init.terms.after d.cfg.before d.c.slot d.target.after.pendingActivateEpoch) ∧
  (∀ d : AddTarget, d.ok → Matched init.terms.after d.cfg.before →
    Room init.terms.after d.cfg.before d.c.slot d.target.after.pendingActivateEpoch)

/-- The original application deadline uses the same window as Incentives. -/
def Application : Prop := ∀ (v : Opening.View) (slot : UInt64) (r : Opening.Plan)
    (c : IncentiveConfig) (p : GovProposal), (Opening.plan v slot).eval = .ok r →
    v.endSlot = p.votingEndSlot → v.delay = c.activationDelayEpochs → v.epoch = c.epochLenSlots →
    r.deadline.toNat = applyDeadline c p

/-- A later pending proposal removes the earlier one's cancellation window. -/
def Replaced : Prop := ∀ id pending epoch applied active deadline : UInt64, id < pending →
  let code := VetoClock.code id pending epoch applied
  VetoClock.activation code = 0 ∧ VetoClock.limitFor code active deadline = 0

def Promises : Prop := Margin ∧ Application ∧ Replaced

end Percolator.Conditional.Audit.GovernanceMargin
