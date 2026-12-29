import Percolator.Futarchy.Audit.Admission
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery
open Percolator.Futarchy.Audit Percolator.Futarchy.Admission Percolator.Futarchy.Admission.Bond
open Percolator.Futarchy.Spot (Pool)
open Percolator.Incentives (GovProposal)

theorem admissionBinding : AdmissionBinding := by
  intro l a v
  dsimp only
  intro h
  svm_query_ok [binding, Decision.q.proposal, Decision.q.pool, Decision.q.realm,
    GovProposal.q.realm, Pool.q.dao, Decision.q.proposalId, GovProposal.q.proposalId,
    Decision.q.endSlot, GovProposal.q.votingEndSlot, Pool.q.baseMint, Spot.custody,
    Decision.q.lockedCoin, Decision.q.outcome, Pool.q.active, Pool.q.decision] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨p,d,r,s,n,e,m,_,_,⟨x,y,_⟩,z,w,rfl⟩ := h
  exact ⟨of_decide_eq_true p, of_decide_eq_true d, of_decide_eq_true r, of_decide_eq_true s,
    n, e, of_decide_eq_true m, of_decide_eq_true x, of_decide_eq_true y,
    of_decide_eq_true z, of_decide_eq_true w, rfl⟩

theorem admissionDeposit : AdmissionDeposit := by
  intro sig slot a v
  dsimp only
  intro h
  svm_query_ok [lockHandler, GovProposal.q.passed, GovProposal.q.pad, readKey] at h
  obtain ⟨len,passed,pad,_,source,rfl⟩ := h
  exact ⟨len, passed, pad, .head _, source, rfl⟩

theorem admissionRefund : AdmissionRefund := by
  intro sig slot a v
  dsimp only
  intro h
  svm_query_ok [releaseHandler, Ticket.q.decision, Ticket.q.owner, Ticket.q.mint, Ticket.q.vault,
    Ticket.q.quantity, Ticket.q.bump] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len,market,user,coin,escrow,bump,_,source,rfl⟩ := h
  exact ⟨len, of_decide_eq_true market, of_decide_eq_true user, of_decide_eq_true coin,
    of_decide_eq_true escrow, bump, source, rfl, rfl⟩

private theorem credit (a b c : UInt64) :
    (checkedAdd a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  rw [checkedAdd_eval_ok_iff]
  refine ⟨fun h => h.2.2, fun eq => ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (MathAuto.toNat_add_eq fits).symm), eq⟩

private theorem debit (a b c : UInt64) :
    (checkedSub a b).eval = .ok c ↔ c.toNat + b.toNat = a.toNat := by
  rw [checkedSub_eval_ok_iff]
  constructor
  · rintro ⟨le,_,eq⟩
    omega
  · intro eq
    have le : b.toNat ≤ a.toNat := by omega
    refine ⟨le, UInt64.toNat_inj.mp ?_, by omega⟩
    rw [MathAuto.toNat_sub_eq le]
    omega

theorem admissionCredit : AdmissionCredit := by
  intro sig slot total v
  by_cases active : v.state.active = 0 <;>
    simp [lockHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, engaged, credit, active]

theorem admissionDebit : AdmissionDebit := by
  intro sig slot total v
  by_cases active : v.state.active = 0 <;> cases attached : v.state.attached <;>
    simp [releaseHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, engaged, debit, active, attached]

theorem admissionWrites : AdmissionWrites := by
  intro sig slot total v u p
  exact ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
    .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem admissionBounds : AdmissionBounds := by
  intro sig slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded lockHandler sig slot
  · dsl_safe lockHandler sig slot
  · dsl_bounded releaseHandler sig slot
  · dsl_safe releaseHandler sig slot

end Percolator.Futarchy.Proofs
