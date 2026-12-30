import Percolator.Futarchy.Audit.GovernanceHistory
import Percolator.Futarchy.Proofs.Resolve

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator.Incentives
open Percolator.GovernanceModule (Proposed Opened proposeHandler VETO)
open Percolator.Futarchy.Audit Percolator.Futarchy.ProposalHistory

private theorem unchanged (a : GovProposal) : Follows a a :=
  ⟨rfl, .inl rfl, fun _ => rfl⟩

private theorem across {a b c : GovProposal} (x : Follows a b) (y : Follows b c) :
    Follows a c := by
  have kind := congrArg GovProposal.actionKind x.same
  change b.actionKind = a.actionKind at kind
  refine ⟨y.same.trans ?_, ?_, ?_⟩
  · conv => lhs; rw [x.same]
  · have ha := x.passed
    have hb := y.passed
    rw [kind] at hb
    simp only [ne_eq, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.reduceToNat] at ha hb ⊢
    omega
  · intro h
    have same := x.failed h
    exact (y.failed (same.symm ▸ h)).trans same

/-- Retain just the effects that matter for identity. The checked addition
    proves strict progress even for a counter near UInt64.max. -/
private inductive Effect : Ledger → Ledger → Prop
  | fresh {s : Ledger} {k : Pubkey} {p : Proposed} {o : Opened} :
      s.row k = none → p.number = s.next p.realm → p.number < o.nextNumber →
      Effect s (issue s k p o)
  | change {s : Ledger} {k : Pubkey} {a b : GovProposal} :
      s.row k = some a → Follows a b → Effect s (put s k b)

private theorem effects {s t : Ledger} (step : Step s t) : Effect s t := by
  cases step with
  | @create k p o slot fresh current ok =>
    refine .fresh fresh current ?_
    simp only [proposeHandler, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at ok
    obtain ⟨endSlot, _, n, add, rfl⟩ := ok
    change (DslArith.checkedAdd p.number 1).eval = .ok n at add
    rw [DslArith.checkedAdd_eval_ok_iff] at add
    have eq := add.2.2
    change p.number < n
    rw [UInt64.lt_iff_toNat_lt, eq]
    simp
  | @settle slot x v won present read _ =>
    obtain ⟨_, _, _, pending, clear, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      (marketBinding slot x v).mp read
    refine .change present ⟨rfl, ?_, fun h => (h clear).elim⟩
    cases won
    · exact .inl pending.symm
    · exact .inr (.inl ⟨pending, rfl⟩)
  | @veto slot x v _ present read _ =>
    obtain ⟨_, _, _, _, _, _, passed, clear, kind, _, _, _, rfl⟩ :=
      (vetoBinding slot x v).mp read
    refine .change present ⟨rfl, .inr (.inr ⟨by rw [show (record x Cancel.target).passed = 1 from passed]; decide, rfl, ?_⟩), fun h => (h clear).elim⟩
    exact fun h => by rw [show (GovProposal.readBytes (x.acct Cancel.target).data).actionKind = 3 from h] at kind; exact UInt8.lt_irrefl _ kind

private theorem persists {s t : Ledger} {k : Pubkey} {a : GovProposal}
    (path : Path s t) (present : s.row k = some a) :
    ∃ b, t.row k = some b ∧ Follows a b := by
  induction path with
  | nil => exact ⟨a, present, unchanged a⟩
  | @more t u _ step ih =>
    obtain ⟨b, atB, ab⟩ := ih
    cases effects step with
    | @fresh j p o vacant _ _ =>
      have different : k ≠ j := by
        rintro rfl
        rw [vacant] at atB
        contradiction
      exact ⟨b, by simp only [issue, put, ite_eq_right different, atB], ab⟩
    | @change j old new atOld follows =>
      by_cases same : k = j
      · subst j
        have eq := Option.some.inj (atB.symm.trans atOld)
        subst old
        exact ⟨new, by simp [put], across ab follows⟩
      · exact ⟨b, by simp only [put, ite_eq_right same, atB], ab⟩

/-- A counter strictly dominates every already issued number in its realm.
    The second clause is proved by induction along with the first. -/
private structure Numbered (s : Ledger) : Prop where
  below : ∀ k a, s.row k = some a → a.proposalId < s.next a.realm
  unique : ∀ k j a b, s.row k = some a → s.row j = some b →
    a.realm = b.realm → a.proposalId = b.proposalId → k = j

private theorem issued {s : Ledger} {k : Pubkey} {p : Proposed} {o : Opened}
    (old : Numbered s) (current : p.number = s.next p.realm) (inc : p.number < o.nextNumber) :
    Numbered (issue s k p o) := by
  have apart : ∀ j b, s.row j = some b → p.realm = b.realm → p.number ≠ b.proposalId := by
    intro j b atB realm
    have bound := old.below j b atB
    rw [current, realm]
    exact fun heq => by rw [heq] at bound; exact (UInt64.lt_irrefl _ bound)
  constructor
  · intro j a atA
    simp only [issue, put] at atA ⊢
    split at atA
    · cases atA
      simpa [opened] using inc
    · have bound := old.below j a atA
      split
      · rename_i same
        rw [same, ← current] at bound
        exact UInt64.lt_trans bound inc
      · exact bound
  · intro i j a b atA atB realm number
    simp only [issue, put] at atA atB
    split at atA <;> split at atB
    · exact Eq.trans (by assumption : i = k) (by assumption : j = k).symm
    · cases atA
      exact (apart j b atB realm number).elim
    · cases atB
      exact (apart i a atA realm.symm number.symm).elim
    · exact old.unique i j a b atA atB realm number

private theorem changed {s : Ledger} {k : Pubkey} {a b : GovProposal}
    (old : Numbered s) (atA : s.row k = some a) (ab : Follows a b) :
    Numbered (put s k b) := by
  have prior : ∀ j p, (put s k b).row j = some p →
      ∃ q, s.row j = some q ∧ q.realm = p.realm ∧ q.proposalId = p.proposalId := by
    intro j p atP
    simp only [put] at atP
    split at atP
    · subst j
      cases atP
      exact ⟨a, atA, (congrArg GovProposal.realm ab.same).symm,
        (congrArg GovProposal.proposalId ab.same).symm⟩
    · exact ⟨p, atP, rfl, rfl⟩
  constructor
  · intro j p atP
    obtain ⟨q, atQ, realm, number⟩ := prior j p atP
    rw [← realm, ← number]
    exact old.below j q atQ
  · intro i j p q atP atQ realm number
    obtain ⟨v, atV, vr, vn⟩ := prior i p atP
    obtain ⟨w, atW, wr, wn⟩ := prior j q atQ
    exact old.unique i j v w atV atW (vr.trans (realm.trans wr.symm)) (vn.trans (number.trans wn.symm))

private theorem numbered {s : Ledger} (path : Path blank s) : Numbered s := by
  induction path with
  | nil =>
    constructor
    · intro k a h
      cases h
    · intro k j a b h
      cases h
  | more _ step ih =>
    cases effects step with
    | fresh _ current inc => exact issued ih current inc
    | change atA ab => exact changed ih atA ab

private theorem appendPath {s t u : Ledger} (left : Path s t) (right : Path t u) : Path s u := by
  induction right with
  | nil => exact left
  | more _ step ih => exact .more ih step

theorem oneProposalPerNumber : OneProposalPerNumber := by
  intro s t k j a b start path atA atB realm number
  obtain ⟨q, atQ, aq⟩ := persists path atA
  have equal := (numbered (appendPath start path)).unique k j q b atQ atB
    ((congrArg GovProposal.realm aq.same).trans realm)
    ((congrArg GovProposal.proposalId aq.same).trans number)
  subst j
  have eq := Option.some.inj (atQ.symm.trans atB)
  subst q
  exact ⟨rfl, aq⟩

theorem whatPassedStays : WhatPassedStays := by
  intro s t k a path atA passed
  obtain ⟨b, atB, ab⟩ := persists path atA
  refine ⟨b, atB, ab, ?_⟩
  rcases ab.passed with h | h | h
  · exact h.symm ▸ passed
  · rw [h.2]; decide
  · rw [h.2.1]; decide

theorem whatFailedStays : WhatFailedStays := by
  intro s t k a path atA failed
  obtain ⟨b, atB, ab⟩ := persists path atA
  exact (ab.failed failed) ▸ atB

end Percolator.Futarchy.Proofs
