import Percolator.Conditional.Audit.Veto
import LeanSVM.Verify.HandlerMeetsPda

/-! # Settlement and delivery of a challenge (22)

The original proposal may be marked vetoed even before scheduling. Only
an already scheduled action needs the distributor CPI. The two optional
calls are sequential. The second one has to succeed on the state returned
by the first. This contract concerns execution through the supplied CPI
handler, without assuming that an arbitrary distributor is Incentives.
-/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Percolator.Conditional.Audit.GovernanceVeto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.Veto
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT)
open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)

abbrev Call := Attempt dispatch 22 count
abbrev gate := Challenge.auth.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff
abbrev burnCall := Close.burnSpec (V := Challenge.State) escrow mint authority token Close.Result.burn

def opcode (s : Challenge.State) : UInt8 :=
  if s.action == SET_RATE then 8 else if s.action == SET_WEIGHT then 10 else 11

def Observed (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  let h := Challenge.finish (gate.signer d.inputs) d.c.slot
  d.metas.length = count ∧ d.Distinct ∧ gate.matchesPda d.inputs = true ∧
  (∀ p ∈ h.specs, p.2.Sat d.inputs p.1) ∧ h.read.eval d.inputs = .ok s ∧
  (Close.settle s.market d.c.slot s.clock.slotLimit (Challenge.wins s) true).eval = .ok r

def Verdict (s : Challenge.State) (slot : UInt64) (r : Close.Result) : Prop :=
  r.spend.toNat ≤ s.market.budget.toNat ∧
  r.remaining.toNat + r.spend.toNat + r.held.toNat =
    s.market.available.toNat + s.market.budget.toNat + s.market.veto.toNat ∧
  (OnGrid s →
    (r.outcome = 1 ↔ Valid s slot ∧ Revoke s) ∧
    (Challenge.deliver r.outcome s.clock.scheduled = true ↔
      (Valid s slot ∧ Revoke s) ∧ s.clock.scheduled = true) ∧
    (¬ Valid s slot → r.outcome = 3 ∧ r.spend = 0 ∧ r.burn = 0) ∧
    (s.clock.slotLimit ≤ slot → r.held = 0 ∧
      r.remaining.toNat = s.market.available.toNat + s.market.budget.toNat + s.market.veto.toNat))

def changes (d : Call) (s : Challenge.State) (r : Close.Result) :
    List (Pubkey × HandlerContract.Contract.Words) :=
  [(d.key decision, [(Session.outcomeOff, r.outcome), (Session.vetoHeldOff, r.held),
      (Session.deadlineOff, s.clock.slotLimit)]),
   (d.key config, [(Percolator.Reward.Rec.Reward.rolloverOff, r.remaining)]),
   (d.key proposal, (Close.publish s.market r).words),
   (d.key target, (GovProposal.set [.word0 PROPOSAL (if r.outcome == 1 then VETOED else PASSED)
      s.action s.targetKind 0]).words)]

/-- One cursor from the transaction, with the very same state passed
    between SPL and the distributor. Inactive stages have no effects. -/
def Delivered (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  ∃ (b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length) (before mid done : SvmState),
    let p := trailingCursor b (prefixIndex count d.enough) count
    before.cpiHandler = d.cpi ∧ before.cpiCalls = [] ∧
    Wrote d.c (commitIx d.c d.metas d.sg before) d.pid (changes d s r) ∧
    (if r.burn != 0 then
      burnCall.toAfterSigned (gate.signer d.inputs) s d.c.slot r p before = .ok () mid
     else before = mid) ∧
    (if Challenge.deliver r.outcome s.clock.scheduled then
      (Challenge.revoke (opcode s)).toAfter s d.c.slot r p mid = .ok () done
     else mid = done) ∧
    (∀ q, d.committed.accts q = (commitIx d.c d.metas d.sg done).accts q) ∧
    d.calls = done.cpiCalls

def Quiet (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  r.burn = 0 → Challenge.deliver r.outcome s.clock.scheduled = false →
    d.calls = [] ∧ WroteBut d.c d.committed d.pid (changes d s r) []

def OnlyIf : Prop := Attempt.Exactly dispatch 22 count ∧
  ∀ d : Call, d.ok → 1 ≤ d.ix.size ∧ ∃ s r, Observed d s r ∧ Verdict s d.c.slot r

def Effect : Prop := ∀ d : Call, d.ok → ∃ s r, Observed d s r ∧
  Verdict s d.c.slot r ∧ Delivered d s r ∧ Quiet d s r

def Promises : Prop := OnlyIf ∧ Effect

end Percolator.Conditional.Audit.GovernanceVeto
