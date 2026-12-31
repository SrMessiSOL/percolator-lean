import Percolator.Conditional.Proofs.ReachableFrame
import LeanSVM.Verify.CallOurs
import Percolator.Reward.Proofs.HistoryBlank

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableKey
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Proofs.ReachableFrame

variable {gov k : Pubkey} {c m z : Chain}

structure Frame (gov : Pubkey) (c m : Chain) (k : Pubkey) : Prop where
  prop : record gov c k → record gov m k ∧
    valueAt m k = { valueAt c k with passed := (valueAt m k).passed, pad := (valueAt m k).pad } ∧
    Status (valueAt c k) (valueAt m k).passed
  back : Shape gov m k → Shape gov c k
  count : realm gov c k → Lasts gov c m k ∧ counter c k ≤ counter m k
  ext : External gov m k

theorem frame (links : Linked gov c) (f : ∀ k, Frame gov c m k) : Change gov c m := by
  refine ofOld links ⟨?_, .inl (fun k h => links.isRecord ((f k).back h.2))⟩
    (fun k h => ((f k).count h).1) (fun k => (f k).back) (fun k => (f k).ext)
  intro k h
  obtain ⟨now, eq, pass⟩ := (f k).prop h
  exact ⟨now, eq, pass, ((f _).count (links.realmOf k h)).2⟩

theorem stable (links : Linked gov c)
    (data : (m.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (m.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (live : (c.acctOrEmpty k).lamports ≠ 0 → (m.acctOrEmpty k).lamports ≠ 0) : Frame gov c m k := by
  have val : valueAt m k = valueAt c k := congrArg GovProposal.readBytes data
  refine ⟨fun h => ⟨⟨live h.1, owner.trans h.2.1, data.symm ▸ h.2.2⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [val]
    exact ⟨rfl, .same⟩
  · unfold Shape
    rw [data, owner]
    exact id
  · intro h
    refine ⟨⟨⟨live h.1, owner.trans h.2.1, data.symm ▸ h.2.2⟩, ?_⟩, ?_⟩
    · unfold Percolator.Governance.Audit.realmAt
      rw [data]
    · unfold counter
      rw [data]
      exact UInt64.le_refl _
  · intro mine
    exact externalOf links (owner.symm.trans mine) data live mine

theorem same (links : Linked gov c) (h : m.acctOrEmpty k = c.acctOrEmpty k) : Frame gov c m k :=
  stable links (congrArg ChainAcct.data h) (congrArg ChainAcct.owner h) (by rw [h]; exact id)

theorem outside (p : ¬record gov c k) (r : ¬realm gov c k) (q : ¬Shape gov m k)
    (e : External gov m k) : Frame gov c m k :=
  ⟨fun h => False.elim (p h), fun h => False.elim (q h), fun h => False.elim (r h), e⟩

theorem extOf {b : Nat} (after : (m.acctOrEmpty k).data.size = b)
    (nm : b ≠ Percolator.Rec.Market.size.toNat) (ni : b ≠ IncentiveConfig.size.toNat)
    (live : b = Percolator.GovernanceModule.GovRealm.size.toNat → (m.acctOrEmpty k).lamports ≠ 0) :
    External gov m k := by
  intro _ shape
  rw [after] at shape
  rcases shape with bad | ⟨size, zero⟩
  · exact False.elim (bad.elim nm ni)
  · exact False.elim (live size zero)

theorem extSize {b : Nat} (after : (m.acctOrEmpty k).data.size = b)
    (nm : b ≠ Percolator.Rec.Market.size.toNat) (ni : b ≠ IncentiveConfig.size.toNat)
    (nr : b ≠ Percolator.GovernanceModule.GovRealm.size.toNat := by decide) : External gov m k :=
  extOf after nm ni fun eq => False.elim (nr eq)

theorem sized {a b : Nat} (before : (c.acctOrEmpty k).data.size = a)
    (after : (m.acctOrEmpty k).data.size = b) (na : a ≠ GovProposal.size.toNat)
    (nr : a ≠ Percolator.GovernanceModule.GovRealm.size.toNat) (nb : b ≠ GovProposal.size.toNat)
    (nm : b ≠ Percolator.Rec.Market.size.toNat) (ni : b ≠ IncentiveConfig.size.toNat)
    (nr' : b ≠ Percolator.GovernanceModule.GovRealm.size.toNat := by first | assumption | decide) :
    Frame gov c m k :=
  outside (fun h => na (before.symm.trans h.2.2.1)) (fun h => nr (before.symm.trans h.2.2.1))
    (fun h => nb (after.symm.trans h.2.1)) (extSize after nm ni nr')

theorem foreign (before : (c.acctOrEmpty k).owner ≠ gov)
    (after : (m.acctOrEmpty k).owner ≠ gov) : Frame gov c m k :=
  outside (fun h => before h.2.1) (fun h => before h.2.1) (fun h => after h.1)
    (fun h => False.elim (after h))

theorem callKey (links : Linked gov c) (kept : OursKept gov c m) (zero : GivenZero gov c m)
    (k : Pubkey) : Frame gov c m k := by
  by_cases own : (c.acctOrEmpty k).owner = gov
  · obtain ⟨e, le⟩ := kept k own
    refine stable links ((congrArg ChainAcct.data e).trans rfl) ((congrArg ChainAcct.owner e).trans rfl) ?_
    intro h n
    rw [n] at le
    exact h (UInt64.le_antisymm le UInt64.zero_le)
  by_cases now : (m.acctOrEmpty k).owner = gov
  · have blank : byteArrayReadU32 (m.acctOrEmpty k).data 0 = 0 := by
      apply Percolator.Reward.Proofs.History.marker_zero
      intro i inside small
      unfold byteArrayRead
      rw [dite_eq_left inside]
      exact (getElem!_pos (m.acctOrEmpty k).data.data i inside).symm.trans (zero k own now i inside small)
    apply outside (fun h => own h.2.1) (fun h => own h.2.1)
    · exact fun h => (by decide : (0 : UInt32) ≠ PROPOSAL) (blank.symm.trans h.2.2)
    · intro _ _
      rw [blank]
      decide
  exact foreign own now


/-- Accounts may be credited during an external call. Their data and
owner and the provenance of every proposal must survive that call. -/
theorem lift (links : Linked gov c) (base : Change gov c m) (old : ∀ k, Shape gov m k → Shape gov c k)
    (kept : OursKept gov m z) (zero : GivenZero gov m z) : Change gov c z := by
  have f := callKey (linkedAfter links base) kept zero
  have back (i : Pubkey) (h : Shape gov z i) := old i ((f i).back h)
  refine ofOld links ⟨?_, .inl (fun i h => links.isRecord (back i h.2))⟩
    (fun i h =>
      let first := base.2.1 i h
      let last := ((f i).count first.1).1
      ⟨last.1, last.2.trans first.2⟩) back (fun i => (f i).ext)
  intro i h
  obtain ⟨atM, eq, status, counterLe⟩ := base.1.retained i h
  have val : valueAt z i = valueAt m i :=
    congrArg GovProposal.readBytes ((congrArg ChainAcct.data (kept i atM.2.1).1).trans rfl)
  refine ⟨((f i).prop atM).1, ?_, ?_,
    UInt64.le_trans counterLe ((f _).count (base.2.1 _ (links.realmOf i h)).1).2⟩
  · rw [val]
    exact eq
  · rw [val]
    exact status

end Percolator.Conditional.Proofs.ReachableKey
