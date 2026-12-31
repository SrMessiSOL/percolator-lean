import Percolator.Conditional.Audit.Numbering
import Percolator.Conditional.Proofs.Constructors
import Percolator.Incentives.Proofs.UsedOnce

/-! Issue numbers from the actual realm constructor and use the
    distributor's own uniqueness results for all three actions. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Numbering
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering

variable {gov : Pubkey} {c m z : Chain}

structure Indexed (gov : Pubkey) (c : Chain) : Prop where
  before : ∀ k, record gov c k → (valueAt c k).proposalId < counter c (valueAt c k).realm
  unique : ∀ k j, record gov c k → record gov c j → (valueAt c k).realm = (valueAt c j).realm →
    (valueAt c k).proposalId = (valueAt c j).proposalId → k = j

theorem created (s : Delta gov c m) {k : Pubkey} (now : record gov m k) (fresh : ¬ record gov c k) :
    (valueAt m k).proposalId = counter c (valueAt m k).realm ∧
    (valueAt m k).proposalId < counter m (valueAt m k).realm ∧
    ∀ j, record gov m j → ¬ record gov c j → k = j := by
  rcases s.issued with old | ⟨d, _, rfl, rfl, ok, only⟩
  · exact False.elim (fresh (old _ now))
  have one := only k now fresh
  obtain ⟨proposal, realm, propOnly, realmOnly, _⟩ := Proposal.effect d ok
  have keep : d.after.acctOrEmpty d.proposal.key = d.committed.acctOrEmpty d.proposal.key := by
    apply d.after_survivor ok
    have h : d.after.acctOrEmpty d.proposal.key =
        { d.c.acctOrEmpty d.proposal.key with data := (d.after.acctOrEmpty d.proposal.key).data } :=
      propOnly.2.1
    rw [h]
    exact propOnly.1
  have keepRealm : d.after.acctOrEmpty d.realm.key = d.committed.acctOrEmpty d.realm.key := by
    apply d.after_survivor ok
    have h : d.after.acctOrEmpty d.realm.key =
        { d.c.acctOrEmpty d.realm.key with data := (d.after.acctOrEmpty d.realm.key).data } :=
      realmOnly.2.1
    rw [h]
    exact realmOnly.1
  have assigned : (valueAt d.committed k).proposalId = d.realm.before.nextProposalId := by
    unfold valueAt
    rw [one, ← keep]
    have h := congrArg Percolator.GovernanceModule.GovProposal.proposalId proposal
    exact h
  have origin : (valueAt d.committed k).realm = d.realm.key := by
    unfold valueAt
    rw [one, ← keep]
    have h := congrArg Percolator.GovernanceModule.GovProposal.realm proposal
    exact h
  have next : counter d.committed d.realm.key = d.realm.before.nextProposalId + 1 :=
    by
      unfold counter
      rw [← keepRealm]
      have h := congrArg Percolator.GovernanceModule.GovRealm.nextProposalId realm
      exact h
  rw [assigned, origin, next]
  refine ⟨rfl, ?_, fun j after new => one.trans (only j after new).symm⟩
  have fit := ((Proposal.whoCan d).mp ok).fits.2
  change d.realm.before.nextProposalId.toNat < (d.realm.before.nextProposalId + 1).toNat
  rw [MathAuto.toNat_add_eq (by exact fit)]
  exact Nat.lt_succ_self _

theorem afterStep (idx : Indexed gov c) (s : Delta gov c m) : Indexed gov m := by
  have below : ∀ k, record gov c k → (valueAt m k).proposalId < counter c (valueAt m k).realm := by
    intro k prior
    rw [(s.retained _ prior).2.1]
    exact idx.before _ prior
  constructor
  · intro k now
    by_cases prev : record gov c k
    · have le := (s.retained k prev).2.2.2
      rw [(s.retained k prev).2.1]
      exact UInt64.lt_of_lt_of_le (idx.before k prev) le
    · exact (created s now prev).2.1
  · intro k j left right realm num
    by_cases a : record gov c k
    · by_cases b : record gov c j
      · rw [(s.retained k a).2.1, (s.retained j b).2.1] at realm num
        exact idx.unique k j a b realm num
      · have lt := below k a
        rw [realm, num, (created s right b).1] at lt
        exact False.elim (UInt64.lt_irrefl _ lt)
    · by_cases b : record gov c j
      · have lt := below j b
        rw [← realm, ← num, (created s left a).1] at lt
        exact False.elim (UInt64.lt_irrefl _ lt)
      · exact (created s left a).2.2 _ right b

theorem indexed (h : Built gov c) : Indexed gov c := by
  induction h with
  | empty none =>
    exact ⟨fun k prev => False.elim (none k prev), fun k _ prev => False.elim (none k prev)⟩
  | more _ s ih => exact afterStep ih s

theorem sameStep (s : Delta gov c m) (k : Pubkey) (p : record gov c k) :
    SameProposal (valueAt c k) (valueAt m k) := by
  obtain ⟨_, eq, status, _⟩ := s.retained k p
  have votes := congrArg GovProposal.yesVotes eq
  change (valueAt m k).yesVotes = (valueAt c k).yesVotes at votes
  refine ⟨by rw [votes]; exact eq, UInt64.le_of_eq votes.symm, ?_⟩
  generalize (valueAt m k).passed = x at status ⊢
  cases status with
  | same => exact .inl rfl
  | approve was => exact .inr (.inl ⟨was, rfl⟩)
  | revoke was kind => exact .inr (.inr ⟨UInt8.le_of_eq was, rfl, kind⟩)

theorem sameTrans {a b d : GovProposal} (x : SameProposal a b) (y : SameProposal b d) :
    SameProposal a d := by
  refine ⟨?_, UInt64.le_trans x.votes y.votes, ?_⟩
  · rw [y.same, x.same]
  · have kind : b.actionKind = a.actionKind := by rw [x.same]
    rcases y.passed with eq | ⟨zero, one⟩ | ⟨low, two, original⟩
    · rw [eq]
      exact x.passed
    · apply Or.inr
      apply Or.inl
      refine ⟨?_, one⟩
      rcases x.passed with h | ⟨old, _⟩ | ⟨_, was, _⟩
      · exact h.symm.trans zero
      · exact old
      · exact False.elim ((by decide : (2 : UInt8) ≠ 0) (was.symm.trans zero))
    · apply Or.inr
      apply Or.inr
      refine ⟨?_, two, fun eq => original (kind.trans eq)⟩
      rcases x.passed with h | ⟨old, _⟩ | ⟨old, _, _⟩
      · rw [← h]
        exact low
      · rw [old]
        decide
      · exact old

def Persist (gov : Pubkey) (c m : Chain) : Prop := ∀ k, record gov c k →
  record gov m k ∧ SameProposal (valueAt c k) (valueAt m k)

theorem extend (s : Delta gov c m) (p : Persist gov m z) : Persist gov c z := by
  intro k prev
  obtain ⟨now, same⟩ := p k (s.retained _ prev).1
  exact ⟨now, sameTrans (sameStep s k prev) same⟩

theorem keeps (p : Persist gov c m) (idx : Indexed gov m) : GovernanceKeeps gov c m := by
  refine ⟨?_, fun k was _ _ => p k was⟩
  intro k j was now realm num
  obtain ⟨here, same⟩ := p k was
  have a : (valueAt m k).realm = (valueAt c k).realm := by rw [same.same]
  have b : (valueAt m k).proposalId = (valueAt c k).proposalId := by rw [same.same]
  have eq := idx.unique k j here now (a.trans realm) (b.trans num)
  subst j
  exact ⟨rfl, same⟩

theorem tick (eq : m.accts = c.accts) : Delta gov c m := by
  have fixed : ∀ k, m.acctOrEmpty k = c.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, eq]
  have recEq : ∀ k, record gov m k = record gov c k := fun k => by unfold record; rw [fixed]
  refine ⟨?_, .inl (fun k h => (recEq k).mp h)⟩
  intro k prev
  refine ⟨(recEq k).mpr prev, ?_⟩
  unfold valueAt counter
  simp only [fixed]
  exact ⟨trivial, .same, UInt64.le_refl _⟩

variable {inc : Deployment} {es : List TxEntry}

theorem project (trace : Trace inc gov c es z) (idx : Indexed gov c) :
    HistoryPath (EntryStep inc) c es z ∧ HistoryPath (GovernedStep inc gov) c es z ∧
    Persist gov c z ∧ Indexed gov z := by
  induction trace with
  | nil =>
    exact ⟨.nil _, .nil _, fun _ was => ⟨was, rfl, UInt64.le_refl _, .inl rfl⟩, idx⟩
  | run step delta _ ih =>
    have middle := afterStep idx delta
    obtain ⟨i, g, pers, last⟩ := ih middle
    have one := keeps (fun k was => ⟨(delta.retained _ was).1, sameStep delta k was⟩) middle
    exact ⟨.entry step i, .entry ⟨.inl step, one⟩ g, extend delta pers, last⟩
  | time slot eq _ ih =>
    have delta := tick (gov := gov) eq
    obtain ⟨i, g, pers, last⟩ := ih (afterStep idx delta)
    exact ⟨.time slot eq i, .time slot eq g, extend delta pers, last⟩
  | reap delta _ ih =>
    obtain ⟨i, g, pers, last⟩ := ih (afterStep idx delta)
    exact ⟨.reap i, .reap g, extend delta pers, last⟩

/-- Two uses of one number are of one proposal, which has not changed its kind or its end of voting. -/
theorem sameNumber {inc gov : Deployment} {cfg : Pubkey} {number : UInt64} {kind₁ kind₂ : UInt8}
    {c₁ c₂ : Chain} {p₁ p₂ : Pubkey} {es : List TxEntry} (reached : Reached entry inc c₁)
    (stays : GovernanceKeeps gov.progId c₁ c₂) (incPath : HistoryPath (EntryStep inc) c₁ es c₂)
    (first : Used inc gov cfg number kind₁ c₁ p₁) (second : Used inc gov cfg number kind₂ c₂ p₂) :
    p₂ = p₁ ∧ kind₂ = kind₁ ∧ (govProposalAt c₂ p₂).votingEndSlot = (govProposalAt c₁ p₁).votingEndSlot := by
  have fixed := (scheduleFixed inc c₁ c₂ _ cfg reached incPath first.record).2
  have realm : (configAt c₂ cfg).govRealm = (configAt c₁ cfg).govRealm := by rw [fixed]
  obtain ⟨one, same⟩ := stays.oneProposalPerNumber p₁ p₂ first.is second.is
    (first.realm.trans (realm.symm.trans second.realm.symm)) (first.number.trans second.number.symm)
  have fields := same.same
  refine ⟨one.symm, ?_, ?_⟩
  · rw [← first.kind, ← second.kind, fields]
  · rw [fields]

/-- The distributor and the joint history can see different numbers of
    entries when one operation becomes several steps of strangers. -/
theorem noRepeat {inc gov : Deployment} {cfg : Pubkey} {number : UInt64}
    {c₁ c₁' c₂ c₂' : Chain} {between through : List TxEntry}
    (reached : Reached entry inc c₁) (use₁ : Uses inc gov cfg number c₁ c₁')
    (use₂ : Uses inc gov cfg number c₂ c₂')
    (incBetween : HistoryPath (EntryStep inc) c₁' between c₂)
    (govFirst : GovernanceKeeps gov.progId c₁ c₁')
    (whole : GovernanceKeeps gov.progId c₁ c₂)
    (govBetween : HistoryPath (GovernedStep inc gov.progId) c₁' through c₂) : False := by
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  have one : ∃ e, EntryStep inc c₁ e c₁' := by
    cases step₁ with
    | incentives run _ => exact ⟨_, run⟩
  obtain ⟨_, one⟩ := one
  have history := HistoryPath.entry one incBetween
  rcases use₁.used reached.1 reached.2.1 with
    ⟨p₁, _, u₁, rfl, applies₁⟩ | ⟨p₁, _, u₁, rfl, applies₁⟩ |
    ⟨d₁, rfl, rfl, ok₁, stepped₁, of₁, names₁, is₁, u₁⟩ <;>
  rcases use₂.used reached.1 reached.2.1 with
    ⟨p₂, _, u₂, rfl, applies₂⟩ | ⟨p₂, _, u₂, rfl, applies₂⟩ |
    ⟨d₂, rfl, rfl, ok₂, stepped₂, of₂, names₂, is₂, u₂⟩
  all_goals obtain ⟨prop, kind, ends⟩ := sameNumber reached whole history u₁ u₂
  all_goals first
    | exact absurd kind (by decide)
    | (subst prop; exact not_twice reached one incBetween applies₁ applies₂ ends)
    | (exact oneTarget_of_keeps inc d₁ d₂ _ reached stepped₁ stepped₂ (names₁ ▸ govFirst)
         (names₁ ▸ govBetween) (of₁.trans of₂.symm) (is₁.trans is₂.symm))

theorem proposalUsedOnce : Once := by
  intro inc gov cfg number c₁ c₁' c₂ c₂' between reached built delta use₁ use₂ path
  have next := afterStep (indexed built) delta
  obtain ⟨incBetween, govBetween, pers, last⟩ := project path next
  have govFirst := keeps (fun k was => ⟨(delta.retained _ was).1, sameStep delta k was⟩) next
  exact noRepeat reached use₁ use₂ incBetween govFirst (keeps (extend delta pers) last) govBetween

#print axioms proposalUsedOnce

end Percolator.Conditional.Proofs.Numbering
