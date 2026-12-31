import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Program

/-! # Opening an Incentives decision, ops 9 and 24

The two guarded queries select the proposal, Reward account, and clock.
A rate or weight change requires the applied-mark address. An addition
requires the new target's address. The latter has different seeds.
The same free quote must fund the decision and its possible veto together.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.BooksOpen
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Opening
open Percolator.Incentives (GovProposal PROPOSAL)
open Percolator.Reward.Rec (Reward)

abbrev Change := Attempt dispatch 9 Decision.count
abbrev AddTarget := Attempt dispatch 24 Addition.count

/-- Round up to atoms at the observed rate, then up to whole lots. -/
def VirtualBid (pot rate lot lots : UInt64) : Prop :=
  0 < lot ∧ ∃ atoms : UInt64, atoms.toNat = (pot.toNat * rate.toNat + 999999) / 1000000 ∧
    lots.toNat = atoms.toNat / lot.toNat + (if atoms.toNat % lot.toNat = 0 then 0 else 1)

/-- Each intermediate fits, including the quote totals. Both virtual
quantities use the same observed rate, independently of future orders. -/
def Funded (v : View) (slot : UInt64) (r : Plan) : Prop :=
  ∃ stop : UInt64, stop.toNat = slot.toNat + v.period.toNat ∧ stop = v.endSlot ∧
  ∃ span : UInt64, span.toNat = v.delay.toNat + 2 ∧
  ∃ duration : UInt64, duration.toNat = span.toNat * v.epoch.toNat ∧
  ∃ deadline : UInt64, deadline.toNat = stop.toNat + duration.toNat ∧
  ∃ budget : UInt64, budget.toNat = v.proposalPot.toNat * v.batches.toNat ∧
  ∃ held : UInt64, held.toNat = v.vetoPot.toNat * v.batches.toNat ∧
  ∃ total : UInt64, total.toNat = budget.toNat + held.toNat ∧
  ∃ committed : UInt64, committed.toNat = v.committed.toNat + total.toNat ∧
  ∃ covered : UInt64, covered.toNat = committed.toNat + v.active.toNat ∧ covered ≤ v.balance ∧
  ∃ proposalLots, VirtualBid v.proposalPot v.rate v.lot proposalLots ∧
  ∃ vetoLots, VirtualBid v.vetoPot v.rate v.lot vetoLots ∧
    (⟨deadline, budget, held, proposalLots, vetoLots, committed⟩ : Plan) = r

def Accounted (v : View) (r : Plan) : Prop :=
  r.budget.toNat = v.proposalPot.toNat * v.batches.toNat ∧
  r.held.toNat = v.vetoPot.toNat * v.batches.toNat ∧
  r.committed.toNat = v.committed.toNat + r.budget.toNat + r.held.toNat ∧
  r.committed.toNat + v.active.toNat ≤ v.balance.toNat

variable {n : Nat} {op : UInt8} (d : Attempt dispatch op n)

def Observed (h : UInt64 → Handler 3 (Fin n) 1 View Plan) (v : View) : Prop :=
  d.metas.length = n ∧ d.Distinct ∧
  (∀ p ∈ (h d.c.slot).specs, p.2.Sat d.inputs p.1) ∧
  (h d.c.slot).read.eval d.inputs = .ok v

def Opened (decision config proposal : Fin n) (v : View) (r : Plan) : Prop :=
  Accounted v r ∧ WroteBut d.c d.committed d.pid
    [(d.key decision, (initSession v.termsKey v.rewardKey v.proposalKey v.watchKey
      v.number d.c.slot v.endSlot r.deadline r.budget r.held r.virtual r.vetoVirtual).words),
     (d.key config, [(Reward.pendingClaimsOff, r.committed)]),
     (d.key proposal, (GovProposal.set [.word0 PROPOSAL 0 v.kind v.targetKind 2]).words)] []

def Change.Allowed (d : Change) : Prop :=
  appliedAddress.matchesPda d.inputs = true ∧
  ∃ v r, Observed d decisionHandler v ∧ Funded v d.c.slot r

def AddTarget.Allowed (d : AddTarget) : Prop :=
  address.matchesPda d.inputs = true ∧
  ∃ v r, Observed d additionHandler v ∧ Funded v d.c.slot r

def Change.OnlyIf : Prop := Attempt.Exactly dispatch 9 Decision.count ∧ ∀ d : Change, d.ok → d.Allowed
def Change.Works : Prop := ∀ d : Change, d.Allowed → d.ok
def Change.Effect : Prop := ∀ d : Change, d.ok → d.calls = [] ∧
  ∃ v r, Observed d decisionHandler v ∧ Funded v d.c.slot r ∧
    Opened d Decision.decision Decision.config Decision.proposal v r

def AddTarget.OnlyIf : Prop := Attempt.Exactly dispatch 24 Addition.count ∧ ∀ d : AddTarget, d.ok → d.Allowed
def AddTarget.Works : Prop := ∀ d : AddTarget, d.Allowed → d.ok
def AddTarget.Effect : Prop := ∀ d : AddTarget, d.ok → d.calls = [] ∧
  ∃ v r, Observed d additionHandler v ∧ Funded v d.c.slot r ∧
    Opened d Addition.decision Addition.config Addition.proposal v r

def Promises : Prop :=
  (Change.OnlyIf ∧ Change.Works ∧ Change.Effect) ∧
  (AddTarget.OnlyIf ∧ AddTarget.Works ∧ AddTarget.Effect)

end Percolator.Conditional.Audit.BooksOpen
