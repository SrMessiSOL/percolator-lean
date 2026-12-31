import Percolator.Conditional.Proofs.ReachableStep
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

theorem change {e : TxEntry} (start : OnChain gov c) (links : Linked gov.progId c)
    (step : EntryStep gov c e m) : Change gov.progId c m := by
  cases e with
  | ours => exact ReachableStep.delta start links step
  | other => exact ReachableFrame.other start.1.2.1 links step

/-- Keep both the indexed history and the original vote count. -/
structure Forward (pid : Pubkey) (c z : Chain) : Prop where
  endState : Built pid z
  links : Linked pid z
  records : Numbering.Persist pid c z
  fixed : ∀ k, record pid c k → (valueAt z k).yesVotes = (valueAt c k).yesVotes

theorem prepend {pid : Pubkey} (s : Delta pid c m) (rest : Forward pid m z) : Forward pid c z := by
  refine ⟨rest.endState, rest.links, Numbering.extend s rest.records, ?_⟩
  intro k was
  rw [rest.fixed k (s.retained k was).1, (s.retained k was).2.1]

theorem follow (start : OnChain gov c) (built : Built gov.progId c) (links : Linked gov.progId c)
    (path : HistoryPath (EntryStep gov) c between z) : Forward gov.progId c z := by
  induction path with
  | nil => exact ⟨built, links, fun _ was => ⟨was, rfl, UInt64.le_refl _, .inl rfl⟩, fun _ _ => rfl⟩
  | entry step _ ih =>
    have s := change start links step
    exact prepend s.1 (ih (later start (.entry step (.nil _))) (.more built s.1) (linkedAfter links s))
  | reap _ ih =>
    have s := ReachableFrame.reap links
    exact prepend s.1 (ih (later start (.reap (.nil _))) (.more built s.1) (linkedAfter links s))
  | time slot eq _ ih =>
    have s := ReachableFrame.time links eq
    exact prepend s.1 (ih (later start (.time slot eq (.nil _))) (.more built s.1) (linkedAfter links s))

theorem built (start : OnChain gov c) : Built gov.progId c ∧ Linked gov.progId c := by
  obtain ⟨⟨same, notSystem, a, history, fresh, path⟩, notToken⟩ := start
  have first : OnChain gov a := ⟨⟨same, notSystem, a, [], fresh, .nil _⟩, notToken⟩
  have none : ∀ k, ¬record gov.progId a k := fun k h => fresh.unowned k h.2.1
  have links : Linked gov.progId a :=
    ⟨fun k h => False.elim (none k h), fun k h => False.elim (fresh.unowned k h.1),
      fun k own => False.elim (fresh.unowned k own)⟩
  have last := follow first (.empty none) links path
  exact ⟨last.endState, last.links⟩

theorem along (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    Forward gov.progId c z := follow start (built start).1 (built start).2 path

theorem keeps (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    GovernanceKeeps gov.progId c z :=
  Numbering.keeps (along start path).records (Numbering.indexed (along start path).endState)

theorem whatPassedStays : WhatPassedStays := by
  rintro dep a b k start ⟨_, path⟩ was
  have runs := along start path
  obtain ⟨now, same⟩ := runs.records k was
  have fields := same.same
  rw [runs.fixed k was] at fields
  exact ⟨now, fields, same.passed⟩

theorem oneProposalPerNumber : OneProposalPerNumber := by
  rintro dep a b k j start ⟨es, path⟩ was now realmEq numberEq
  obtain ⟨rfl, _⟩ := (keeps start path).oneProposalPerNumber k j was now realmEq numberEq
  exact ⟨rfl, (whatPassedStays dep a b _ start ⟨es, path⟩ was).2⟩

theorem aVetoHitsItsTarget : AVetoHitsItsTarget := by
  intro dep a k d start leads run ok was realmEq numberEq
  obtain ⟨there, realmId, numberId⟩ := ReachableVeto.targetOf d ok
  rw [run.1] at there
  obtain ⟨eq, same⟩ := oneProposalPerNumber dep a d.c k _ start leads was there
    (realmEq.trans realmId.symm) (numberEq.trans numberId.symm)
  exact ⟨eq.symm, same⟩

theorem governed {inc : Deployment} (start : OnChain gov c)
    (path : HistoryPath (JoinedStep inc gov) c between z) :
    HistoryPath (GovernedStep inc gov.progId) c between z := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨_, way⟩ := step.governanceSees
    refine .entry ⟨?_, keeps start way⟩ (ih (later start way))
    cases step with
    | incentives run _ => exact .inl run
    | governance _ forInc => exact .inr forInc
    | third forInc _ => exact .inr forInc
  | reap _ ih => exact .reap (ih (later start (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (later start (.time slot accts (.nil _))))

theorem proposalUsedOnce : Audit.Reachable.ProposalUsedOnce := by
  intro inc gov cfg number a b c d between reached start first second path
  obtain ⟨_, _, _, _, step⟩ := first.step
  have one : ∃ e, EntryStep inc a e b := by
    cases step with
    | incentives run _ => exact ⟨_, run⟩
  obtain ⟨_, one⟩ := one
  obtain ⟨_, firstGov⟩ := step.governanceSees
  have next := later start firstGov
  obtain ⟨⟨_, incPath⟩, _⟩ := joinedSees path
  obtain ⟨_, wholeGov⟩ := (joinedSees (HistoryPath.entry step path)).2
  have whole := keeps start wholeGov
  have history := HistoryPath.entry one incPath
  rcases first.used reached.1 reached.2.1 with
    ⟨p₁, _, u₁, rfl, applies₁⟩ | ⟨p₁, _, u₁, rfl, applies₁⟩ |
    ⟨d₁, rfl, rfl, ok₁, stepped₁, of₁, names₁, is₁, u₁⟩ <;>
  rcases second.used reached.1 reached.2.1 with
    ⟨p₂, _, u₂, rfl, applies₂⟩ | ⟨p₂, _, u₂, rfl, applies₂⟩ |
    ⟨d₂, rfl, rfl, ok₂, stepped₂, of₂, names₂, is₂, u₂⟩
  all_goals obtain ⟨prop, kind, ends⟩ := Numbering.sameNumber reached whole history u₁ u₂
  all_goals first
    | exact absurd kind (by decide)
    | (subst prop; exact not_twice reached one incPath applies₁ applies₂ ends)
    | (exact oneTarget_of_keeps inc d₁ d₂ _ reached stepped₁ stepped₂ (names₁ ▸ keeps start firstGov)
         (names₁ ▸ governed next path) (of₁.trans of₂.symm) (is₁.trans is₂.symm))

theorem promises : Audit.Reachable.Promises :=
  ⟨oneProposalPerNumber, whatPassedStays, aVetoHitsItsTarget, proposalUsedOnce⟩

#print axioms promises

end Percolator.Conditional.Proofs.Reachable
