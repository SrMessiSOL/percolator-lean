import Percolator.Conditional.Audit.Reachable
import Percolator.Conditional.Proofs.Numbering
import LeanSVM.Verify.HistoryStays

/-! # The realm behind every proposal and the lamports behind every GVRP

Funding is maintained even within a transaction. Otherwise a credit from
another program could turn a zero-lamport account into a new proposal.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableFrame
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Audit.Reachable

def realm (gov : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  Percolator.Governance.Audit.IsRealm c gov k

def Shape (gov : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = gov ∧ (c.acctOrEmpty k).data.size = GovProposal.size.toNat ∧
    byteArrayReadU32 (c.acctOrEmpty k).data 0 = PROPOSAL

open Percolator.GovernanceModule (GovRealm GOV_REALM_MAGIC)
open Percolator.Governance.Audit (realmAt)

/-- The change of a realm may advance its counter but never the length of its vote. -/
def Lasts (gov : Pubkey) (c m : Chain) (k : Pubkey) : Prop :=
  realm gov m k ∧ (realmAt m k).votingPeriodSlots = (realmAt c k).votingPeriodSlots

/-- No Core market, distributor configuration or unfunded realm belongs to B. -/
def External (gov : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = gov →
    (((c.acctOrEmpty k).data.size = Percolator.Rec.Market.size.toNat ∨
      (c.acctOrEmpty k).data.size = IncentiveConfig.size.toNat) ∨
      ((c.acctOrEmpty k).data.size = GovRealm.size.toNat ∧ (c.acctOrEmpty k).lamports = 0)) →
    byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ Percolator.MAGIC_MARKET ∧
    byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ IncentiveConfig.marker ∧
    byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ GOV_REALM_MAGIC

structure Linked (gov : Pubkey) (c : Chain) : Prop where
  realmOf : ∀ k, record gov c k → realm gov c (valueAt c k).realm
  funded : ∀ k, Shape gov c k → (c.acctOrEmpty k).lamports ≠ 0
  external : ∀ k, External gov c k

def Change (gov : Pubkey) (c m : Chain) : Prop :=
  Delta gov c m ∧ (∀ k, realm gov c k → Lasts gov c m k) ∧
    (∀ k, Shape gov m k → (m.acctOrEmpty k).lamports ≠ 0) ∧ ∀ k, External gov m k

variable {gov : Pubkey} {c m : Chain}

theorem Linked.ext (links : Linked gov c) (k : Pubkey) (mine : (c.acctOrEmpty k).owner = gov)
    (size : (c.acctOrEmpty k).data.size = Percolator.Rec.Market.size.toNat ∨
      (c.acctOrEmpty k).data.size = IncentiveConfig.size.toNat) :
    byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ Percolator.MAGIC_MARKET ∧
    byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ IncentiveConfig.marker :=
  let h := links.external k mine (.inl size)
  ⟨h.1, h.2.1⟩

theorem Linked.realmLive (links : Linked gov c) (k : Pubkey) (own : (c.acctOrEmpty k).owner = gov)
    (size : (c.acctOrEmpty k).data.size = GovRealm.size.toNat)
    (tag : byteArrayReadU32 (c.acctOrEmpty k).data 0 = GOV_REALM_MAGIC) :
    (c.acctOrEmpty k).lamports ≠ 0 :=
  fun zero => (links.external k own (.inr ⟨size, zero⟩)).2.2 tag

theorem Linked.isRecord (links : Linked gov c) {k : Pubkey} (shape : Shape gov c k) :
    record gov c k := ⟨links.funded k shape, shape⟩

theorem ofOld (links : Linked gov c) (delta : Delta gov c m)
    (realms : ∀ k, realm gov c k → Lasts gov c m k)
    (old : ∀ k, Shape gov m k → Shape gov c k)
    (outside : ∀ k, External gov m k) : Change gov c m :=
  ⟨delta, realms, fun k shape => (delta.retained k (links.isRecord (old k shape))).1.1, outside⟩

theorem linkedAfter (links : Linked gov c) (change : Change gov c m) : Linked gov m := by
  refine ⟨?_, change.2.2.1, change.2.2.2⟩
  intro k now
  refine (change.2.1 _ ?_).1
  by_cases old : record gov c k
  · rw [(change.1.retained _ old).2.1]
    exact links.realmOf k old
  rcases change.1.issued with all | ⟨d, pid, rfl, rfl, ok, only⟩
  · exact absurd (all _ now) old
  have key := only k now old
  obtain ⟨proposal, _, propOnly, _⟩ := Proposal.effect d ok
  have keep : d.after.acctOrEmpty d.proposal.key = d.committed.acctOrEmpty d.proposal.key := by
    apply d.after_survivor ok
    have h : d.after.acctOrEmpty d.proposal.key =
        { d.c.acctOrEmpty d.proposal.key with data := (d.after.acctOrEmpty d.proposal.key).data } :=
      propOnly.2.1
    rw [h]
    exact propOnly.1
  have origin : (valueAt d.committed k).realm = d.realm.key := by
    unfold valueAt
    rw [key, ← keep]
    exact congrArg Percolator.GovernanceModule.GovProposal.realm proposal
  rw [origin, ← pid]
  exact ((Proposal.whoCan d).mp ok).realm.2

/-- What is needed of steps that write neither realms nor proposals. -/
def Stable (gov : Pubkey) (c m : Chain) : Prop := ∀ k,
  (c.acctOrEmpty k).owner = gov → (c.acctOrEmpty k).lamports ≠ 0 →
    (m.acctOrEmpty k).lamports ≠ 0 ∧ (m.acctOrEmpty k).owner = gov ∧
    (m.acctOrEmpty k).data = (c.acctOrEmpty k).data

def Unwritten (gov : Pubkey) (c m : Chain) : Prop := ∀ k,
    (m.acctOrEmpty k).owner = gov → 4 ≤ (m.acctOrEmpty k).data.size →
    ((c.acctOrEmpty k).owner = gov ∧ (m.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∨
      byteArrayReadU32 (m.acctOrEmpty k).data 0 = 0

theorem externalOf (links : Linked gov c) {k : Pubkey}
    (own : (c.acctOrEmpty k).owner = gov)
    (data : (m.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (live : (c.acctOrEmpty k).lamports ≠ 0 → (m.acctOrEmpty k).lamports ≠ 0) :
    External gov m k := by
  intro _ shape
  rw [data] at shape ⊢
  apply links.external k own
  rcases shape with size | ⟨size, zero⟩
  · exact .inl size
  · exact .inr ⟨size, Classical.byContradiction fun h => live h zero⟩

theorem unchanged (links : Linked gov c) (stable : Stable gov c m)
    (untouched : Unwritten gov c m) : Change gov c m := by
  have old (k : Pubkey) (shape : Shape gov m k) : Shape gov c k := by
    rcases untouched k shape.1 (by rw [shape.2.1]; decide) with ⟨own, data⟩ | blank
    · exact ⟨own, data ▸ shape.2⟩
    · exact False.elim ((by decide : (0 : UInt32) ≠ PROPOSAL) (blank.symm.trans shape.2.2))
  have outside (k : Pubkey) : External gov m k := by
    intro own size
    have long : 4 ≤ (m.acctOrEmpty k).data.size := by
      rcases size with pair | ⟨eq, _⟩
      · rcases pair with eq | eq <;> rw [eq] <;> decide
      · rw [eq]
        decide
    rcases untouched k own long with ⟨mine, data⟩ | blank
    · exact externalOf (m := m) links mine data (fun h => (stable k mine h).1) own size
    · rw [blank]
      decide
  have remains (k : Pubkey) (was : record gov c k) :
      record gov m k ∧ valueAt m k = valueAt c k := by
    obtain ⟨live, mine, data⟩ := stable k was.2.1 was.1
    exact ⟨⟨live, mine, data ▸ was.2.2⟩, congrArg GovProposal.readBytes data⟩
  have realms (k : Pubkey) (was : realm gov c k) :
      Lasts gov c m k ∧ counter m k = counter c k := by
    obtain ⟨live, mine, data⟩ := stable k was.2.1 was.1
    refine ⟨⟨⟨live, mine, data ▸ was.2.2⟩, ?_⟩, ?_⟩
    · unfold realmAt
      rw [data]
    · unfold counter
      rw [data]
  refine ofOld links ⟨?_, .inl (fun k h => links.isRecord (old k h.2))⟩
    (fun k h => (realms k h).1) old outside
  intro k was
  refine ⟨(remains k was).1, ?_⟩
  rw [(remains k was).2, (realms _ (links.realmOf k was)).2]
  exact ⟨rfl, .same, UInt64.le_refl _⟩

theorem time (links : Linked gov c) (eq : m.accts = c.accts) : Change gov c m := by
  have same : ∀ k, m.acctOrEmpty k = c.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, eq]
  apply unchanged links
  · intro k own live
    rw [same]
    exact ⟨live, own, rfl⟩
  · intro k now _
    rw [same] at now ⊢
    exact .inl ⟨now, rfl⟩

theorem reap (links : Linked gov c) : Change gov c (reapZeroLamportAccounts c) := by
  apply unchanged links
  · intro k mine funded
    have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
      cases had : c.accts k with
      | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) funded
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ funded⟩
        rw [old]
        simp only [Chain.acctOrEmpty, kept]
    rw [same]
    exact ⟨funded, mine, rfl⟩
  · intro k now long
    cases get : (reapZeroLamportAccounts c).accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at long
      exact False.elim ((by decide : ¬ 4 ≤ (0 : Nat)) long)
    | some a =>
      have had := (reapZeroLamportAccounts_accts_some.mp get).1
      have eq : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k :=
        by simp only [Chain.acctOrEmpty, get, had]
      rw [eq] at now ⊢
      exact .inl ⟨now, rfl⟩

theorem other {dep : Deployment} {p : Pubkey} (notSystem : dep.progId ≠ systemProgId)
    (links : Linked dep.progId c) (step : EntryStep dep c (.other p) m) : Change dep.progId c m := by
  cases step with
  | other notOurs rules _ =>
    have owned (k : Pubkey) (mine : (c.acctOrEmpty k).owner = dep.progId) :
        (m.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
        (m.acctOrEmpty k).owner = dep.progId ∧
        (c.acctOrEmpty k).lamports.toNat ≤ (m.acctOrEmpty k).lamports.toNat := by
      cases had : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, had] at mine
        exact absurd mine.symm notSystem
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        rw [old] at mine
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => notOurs (same.symm.trans mine)
        have new : m.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        rw [old, new]
        exact ⟨rfl, mine, more⟩
    apply unchanged links
    · intro k mine live
      obtain ⟨eq, own, more⟩ := owned k mine
      refine ⟨fun zero => live ?_, own, eq⟩
      have none_ : (m.acctOrEmpty k).lamports.toNat = 0 := congrArg UInt64.toNat zero
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp (none_ ▸ more))
    · intro k own long
      by_cases mine : (c.acctOrEmpty k).owner = dep.progId
      · exact .inl ⟨mine, (owned k mine).1⟩
      cases get : m.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at own
        exact absurd own.symm notSystem
      | some a =>
        have new : m.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [new] at own long ⊢
        have zeros := rules.assignZeroInit dep.progId k a (fun same => notOurs same.symm) (by
          cases had : c.accts k with
          | none => exact .inl rfl
          | some x =>
            refine .inr ⟨x, rfl, ?_⟩
            simpa only [Chain.acctOrEmpty, had] using mine) get own
        apply Or.inr
        unfold byteArrayReadU32
        simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
        rfl

end Percolator.Conditional.Proofs.ReachableFrame
