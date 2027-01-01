import Percolator.Conditional.Proofs.ReachableVeto

/-! # From a fresh deployment of B to a single use of a proposal number

Every step is projected here, including strangers and removals. In the
two-program result a distributor operation can see several stranger steps
of governance, or the other way round. We use each program's own path.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.Reachable
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Audit.Reachable
open Percolator.Conditional.Proofs.ReachableFrame

variable {gov : Deployment} {c m z : Chain} {between : List TxEntry}

theorem later (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    OnChain gov z := ⟨start.1.later path, start.2⟩

/-- Keep both the indexed history and the original vote count. -/
structure Forward (pid : Pubkey) (c z : Chain) : Prop where
  endState : Built pid z
  links : Linked pid z
  records : Numbering.Persist pid c z
  fixed : ∀ k, record pid c k → (valueAt z k).yesVotes = (valueAt c k).yesVotes
  realms : ∀ k, realm pid c k → Lasts pid c z k

theorem prepend {pid : Pubkey} (s : Change pid c m) (rest : Forward pid m z) : Forward pid c z := by
  refine ⟨rest.endState, rest.links, Numbering.extend s.1 rest.records, ?_, ?_⟩
  · intro k was
    rw [rest.fixed k (s.1.retained k was).1, (s.1.retained k was).2.1]
  · intro k was
    have first := s.2.1 k was
    have last := rest.realms k first.1
    exact ⟨last.1, last.2.trans first.2⟩

/-- Every successful instruction of this dispatcher. The concrete proof
    checks each opcode, independently of the induction on histories. -/
def DispatchRule : Prop := ∀ {dep : Deployment} {a b : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {calls : List CpiCall}, OnChain dep a → Linked dep.progId a →
    EntryStep dep a (.ours ms sg ix calls) b → Change dep.progId a b

namespace Projection

theorem change (checked : DispatchRule) {e : TxEntry} (start : OnChain gov c) (links : Linked gov.progId c)
    (step : EntryStep gov c e m) : Change gov.progId c m := by
  cases e with
  | ours => exact checked start links step
  | other => exact ReachableFrame.other start.1.2.1 links step

theorem follow (checked : DispatchRule) (start : OnChain gov c) (built : Built gov.progId c)
    (links : Linked gov.progId c)
    (path : HistoryPath (EntryStep gov) c between z) : Forward gov.progId c z := by
  induction path with
  | nil => exact ⟨built, links, fun _ was => ⟨was, rfl, UInt64.le_refl _, .inl rfl⟩,
      fun _ _ => rfl, fun _ was => ⟨was, rfl⟩⟩
  | entry step _ ih =>
    have s := change checked start links step
    exact prepend s (ih (later start (.entry step (.nil _))) (.more built s.1) (linkedAfter links s))
  | reap _ ih =>
    have s := ReachableFrame.reap links
    exact prepend s (ih (later start (.reap (.nil _))) (.more built s.1) (linkedAfter links s))
  | time slot eq _ ih =>
    have s := ReachableFrame.time links eq
    exact prepend s (ih (later start (.time slot eq (.nil _))) (.more built s.1) (linkedAfter links s))

theorem built (checked : DispatchRule) (start : OnChain gov c) : Built gov.progId c ∧ Linked gov.progId c := by
  obtain ⟨⟨same, notSystem, a, history, fresh, path⟩, notToken⟩ := start
  have first : OnChain gov a := ⟨⟨same, notSystem, a, [], fresh, .nil _⟩, notToken⟩
  have none : ∀ k, ¬record gov.progId a k := fun k h => fresh.unowned k h.2.1
  have links : Linked gov.progId a :=
    ⟨fun k h => False.elim (none k h), fun k h => False.elim (fresh.unowned k h.1),
      fun k own => False.elim (fresh.unowned k own)⟩
  have last := follow checked first (.empty none) links path
  exact ⟨last.endState, last.links⟩

theorem along (checked : DispatchRule) (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    Forward gov.progId c z := follow checked start (built checked start).1 (built checked start).2 path

theorem keeps (checked : DispatchRule) (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    GovernanceKeeps gov.progId c z :=
  Numbering.keeps (along checked start path).records (Numbering.indexed (along checked start path).endState)

theorem whatPassedStays (checked : DispatchRule) : WhatPassedStays := by
  rintro dep a b k start ⟨_, path⟩ was
  have runs := along checked start path
  obtain ⟨now, same⟩ := runs.records k was
  have fields := same.same
  rw [runs.fixed k was] at fields
  exact ⟨now, fields, same.passed⟩

theorem oneProposalPerNumber (checked : DispatchRule) : OneProposalPerNumber := by
  rintro dep a b k j start ⟨es, path⟩ was now realmEq numberEq
  obtain ⟨rfl, _⟩ := (keeps checked start path).oneProposalPerNumber k j was now realmEq numberEq
  exact ⟨rfl, (whatPassedStays checked dep a b _ start ⟨es, path⟩ was).2⟩

theorem aVetoHitsItsTarget (checked : DispatchRule) : AVetoHitsItsTarget := by
  intro dep a k d start leads run ok was realmEq numberEq
  obtain ⟨there, realmId, numberId⟩ := ReachableVeto.targetOf d ok
  rw [run.1] at there
  obtain ⟨eq, same⟩ := oneProposalPerNumber checked dep a d.c k _ start leads was there
    (realmEq.trans realmId.symm) (numberEq.trans numberId.symm)
  exact ⟨eq.symm, same⟩

theorem governed (checked : DispatchRule) {inc : Deployment} (start : OnChain gov c)
    (path : HistoryPath (JoinedStep inc gov) c between z) :
    HistoryPath (GovernedStep inc gov.progId) c between z := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨_, way⟩ := step.governanceSees
    refine .entry ⟨?_, keeps checked start way⟩ (ih (later start way))
    cases step with
    | incentives run _ => exact .inl run
    | governance _ forInc => exact .inr forInc
    | third forInc _ => exact .inr forInc
  | reap _ ih => exact .reap (ih (later start (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (later start (.time slot accts (.nil _))))

theorem proposalUsedOnce (checked : DispatchRule) : Audit.Reachable.ProposalUsedOnce := by
  intro inc gov cfg number a b c d between reached start first second path
  obtain ⟨_, _, _, _, step⟩ := first.step
  obtain ⟨_, firstGov⟩ := step.governanceSees
  have next := later start firstGov
  obtain ⟨⟨_, incPath⟩, _⟩ := joinedSees path
  obtain ⟨_, wholeGov⟩ := (joinedSees (HistoryPath.entry step path)).2
  exact Numbering.noRepeat reached first second incPath (keeps checked start firstGov)
    (keeps checked start wholeGov) (governed checked next path)

end Projection

end Percolator.Conditional.Proofs.Reachable
