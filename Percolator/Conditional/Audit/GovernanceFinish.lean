import Percolator.Conditional.Audit.Finish

/-! # Admission of an original decision (19)

In addition to the delivery promise, characterize the caller's inputs.
The checked arithmetic is stated as equations on natural numbers, including
the intermediate sum of the two holds. A positive burn also needs the
token program to accept the declared CPI after the three account writes.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.GovernanceFinish
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Conditional.Close.Finish Percolator.Conditional.Audit.Finish

abbrev gate := Close.auth.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff
abbrev burnCall := Close.burnSpec (V := Close.View) escrow mint authority token Close.Result.burn
def nonzero (_ : Close.View) (_ : UInt64) (r : Close.Result) : Bool := r.burn != 0
abbrev checks (s : PdaSigner (Fin count)) (now : UInt64) :=
  (Close.handler s now).toVerifiedHandlerN

def Observed (d : Call) (v : Close.View) : Prop :=
  (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
  v.kind < 3

/-- All amounts, including temporary balances, have to fit in a word. -/
def Quote (v : Close.View) (slot : UInt64) (r : Close.Result) : Prop :=
  let voided := cancelled v slot
  let wins := gt v.prices.yes v.prices.no
  let outcome := Depth.pick voided 3 (Depth.pick wins 1 2)
  let cost := Depth.pick voided 0 (Depth.pick wins v.yesCost v.noCost)
  let burn := Depth.pick voided 0 (Depth.pick wins v.yesBurn v.noBurn)
  let held := Depth.pick (outcome == 1) v.veto 0
  slot ≥ v.stop ∧ (voided || v.combined == v.batches) = true ∧
    ∃ unspent : UInt64, unspent.toNat + cost.toNat = v.budget.toNat ∧
    ∃ both : UInt64, both.toNat = unspent.toNat + v.veto.toNat ∧
    ∃ free : UInt64, free.toNat + held.toNat = both.toNat ∧
    ∃ committed : UInt64, committed.toNat + free.toNat = v.committed.toNat ∧
      (⟨outcome, cost, burn, committed, held⟩ : Close.Result) = r

def Allowed (d : Call) : Prop :=
  1 ≤ d.ix.size ∧ d.metas.length = count ∧ d.Distinct ∧ gate.matchesPda d.inputs = true ∧
  (∀ p ∈ (checks (gate.signer d.inputs) d.c.slot).specs, p.2.Sat d.inputs p.1) ∧
  ∃ v r, Observed d v ∧ Quote v d.c.slot r

def TokenReady (d : Call) : Prop :=
  gate.bounded d.inputs ∧ ∀ v r, Observed d v → Quote v d.c.slot r → r.burn ≠ 0 →
    Handler.CanCall d.inputs (gate.key.get d.inputs :: d.sg)
      (burnCall.target.eval d.inputs) burnCall v d.c.slot r ∧
    d.CalleeAccepts { checks (gate.signer d.inputs) d.c.slot with } burnCall v r

def OnlyIf : Prop := ∀ d : Call, d.ok → Allowed d
def Works : Prop := ∀ d : Call, Allowed d → TokenReady d → d.ok
def Promises : Prop := Exactly ∧ OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.GovernanceFinish
