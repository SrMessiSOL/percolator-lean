import Percolator.Conditional.Proofs.ReachableFrame
import Percolator.Conditional.Proofs.GovernanceVeto
import Percolator.Conditional.Proofs.Records
import Percolator.Incentives.Proofs.Records

/-! # The two reads that bind a challenge to its original proposal -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableVeto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Audit.GovernanceVeto
open Percolator.GovernanceModule (VETO SET_RATE)
open Percolator.Incentives (GovProposal IncentiveConfig)
open Percolator.Conditional.Proofs.ReachableFrame (Linked)

private theorem linkFields {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (terms original target proposal : Fin n)
    (read : (Challenge.checkLink terms original target proposal).eval d.inputs = .ok ()) :
    (valueAt d.c (d.key proposal)).actionKind = VETO ∧
    (valueAt d.c (d.key proposal)).realm = (Terms.readBytes (d.inputs.acct terms).data).realm ∧
    (valueAt d.c (d.key proposal)).newValue = (Session.readBytes (d.inputs.acct original).data).number := by
  query_ok [Challenge.checkLink, GovProposal.eval_q.actionKind, GovProposal.q.realm, Terms.q.realm,
    GovProposal.q.targetKey, GovProposal.eval_q.newValue, Session.eval_q.number,
    GovProposal.eval_q.pad, and_assoc] at read
  obtain ⟨_, _, kind, realm, _, number, _⟩ := read
  exact ⟨kind, realm, number⟩

theorem checkLink {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (terms original target proposal : Fin n)
    (read : (Challenge.checkLink terms original target proposal).eval d.inputs = .ok ()) :
    (valueAt d.c (d.key proposal)).actionKind = VETO :=
  (linkFields d terms original target proposal read).1

open Percolator.Conditional.Challenge.Finish

private theorem clockFields (d : Call) (v : VetoClock.Timing)
    (read : (VetoClock.timing terms original target inc watch mark).eval d.inputs = .ok v) :
    (valueAt d.c (d.key target)).realm = (Terms.readBytes (d.inputs.acct terms).data).realm ∧
    (valueAt d.c (d.key target)).proposalId = (Session.readBytes (d.inputs.acct original).data).number ∧
    (valueAt d.c (d.key target)).passed = 1 ∧
    (valueAt d.c (d.key target)).actionKind ≠ VETO ∧
    (d.inputs.acct inc).owner = (Terms.readBytes (d.inputs.acct terms).data).incProgram ∧
    UInt64.ofNat (d.inputs.acct inc).data.size = IncentiveConfig.size ∧
    byteArrayReadU32 (d.inputs.acct inc).data 0 = IncentiveConfig.marker := by
  query_ok [VetoClock.timing, Session.q.terms, Session.q.proposal, Session.eval_q.outcome,
    GovProposal.q.realm, Terms.q.realm, GovProposal.eval_q.passed, Session.eval_q.number,
    GovProposal.eval_q.proposalId, GovProposal.eval_q.actionKind, Terms.q.incentives,
    Terms.q.incProgram, Query.size] at read
  obtain ⟨_, _, _, realm, passed, number, bound, _, own, size, tag, _⟩ := read
  refine ⟨realm, number, passed, ?_, own, size, tag⟩
  have small : (valueAt d.c (d.key target)).actionKind ≤ SET_RATE := bound
  intro eq
  rw [eq] at small
  exact (by decide : ¬ VETO ≤ SET_RATE) small

private theorem reads {d : Call} {s : Challenge.State} {r : Close.Result} (seen : Observed d s r) :
    (Challenge.checkLink terms original target proposal).eval d.inputs = .ok () ∧
    (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok s.market ∧
    (VetoClock.timing terms original target inc watch mark).eval d.inputs = .ok s.clock ∧
    s.action = (valueAt d.c (d.key target)).actionKind ∧
    s.targetKind = (valueAt d.c (d.key target)).targetKind ∧
    (Terms.readBytes (d.inputs.acct terms).data).incProgram = d.key distributor := by
  obtain ⟨_, _, _, _, read, _⟩ := seen
  query_ok [Challenge.finish, Session.q.original, Session.eval_q.used, Terms.q.incProgram,
    GovProposal.eval_q.actionKind, GovProposal.eval_q.targetKind, Terms.eval_q.low,
    Terms.eval_q.step, Terms.eval_q.period, Terms.eval_q.exception] at read
  obtain ⟨link, _, _, program, v, market, evidence, _, clock, timing, rfl⟩ := read
  exact ⟨link, market, timing, rfl, rfl, program⟩

theorem identifies {d : Call} {s : Challenge.State} {r : Close.Result} (seen : Observed d s r) :
    (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok s.market ∧
    (valueAt d.c (d.key target)).passed = 1 ∧
    (valueAt d.c (d.key target)).actionKind ≠ VETO ∧
    s.action = (valueAt d.c (d.key target)).actionKind ∧
    s.targetKind = (valueAt d.c (d.key target)).targetKind := by
  obtain ⟨_, market, timing, action, recipient, _⟩ := reads seen
  obtain ⟨_, _, passed, kind, _⟩ := clockFields d _ timing
  exact ⟨market, passed, kind, action, recipient⟩

/-- The distributor named by the terms owns a configuration of its own.
    B never emits such an account, even one without lamports. -/
theorem other22 (d : Call) (s : Challenge.State) (r : Close.Result) (obs : Observed d s r)
    (links : Linked d.pid d.c) : d.key distributor ≠ d.pid := by
  obtain ⟨_, _, timing, _, _, program⟩ := reads obs
  obtain ⟨_, _, _, _, own, size, tag⟩ := clockFields d _ timing
  have small : (d.c.acctOrEmpty (d.key inc)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[inc.val]'(Nat.lt_of_lt_of_le inc.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : (d.c.acctOrEmpty (d.key inc)).data.size = IncentiveConfig.size.toNat := by
    rw [← size, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt small).symm
  intro self
  exact (links.ext (d.key inc) (own.trans (program.trans self)) (.inr sized)).2 tag

theorem targetOf (d : Call) (ok : d.ok) :
    record d.pid d.c (d.key target) ∧
    (valueAt d.c (d.key target)).realm = (valueAt d.c (d.key proposal)).realm ∧
    (valueAt d.c (d.key target)).proposalId = (valueAt d.c (d.key proposal)).newValue := by
  obtain ⟨_, s, r, seen, _⟩ := GovernanceVeto.onlyIf.2 d ok
  obtain ⟨link, _, timing, _⟩ := reads seen
  obtain ⟨_, byRealm, byNumber⟩ := linkFields d terms original target proposal link
  obtain ⟨realm, number, _⟩ := clockFields d _ timing
  obtain ⟨_, _, _, specs, _⟩ := seen
  have sat := specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have targetRecord := (d.sat_record target (proposalSpec true) rfl rfl rfl rfl (by decide)).mp sat
  exact ⟨targetRecord.2.2, realm.trans byRealm.symm, number.trans byNumber.symm⟩

end Percolator.Conditional.Proofs.ReachableVeto
