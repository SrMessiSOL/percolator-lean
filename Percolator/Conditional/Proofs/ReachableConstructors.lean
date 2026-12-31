import Percolator.Conditional.Proofs.ReachableKey

/-! # Opening a realm and allocating a proposal number

The two constructors require blank tags. Only the proposal constructor
can issue a GVRP, and it increments the counter of its own realm.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.ReachableConstructors
open LeanSVM LeanSVM.Verify
open Percolator.GovernanceModule (GovRealm GovProposal GOV_REALM_MAGIC GOV_PROP_MAGIC)
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Proofs.ReachableFrame Percolator.Conditional.Proofs.ReachableKey

private theorem written {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok)
    {R : Type} {read : ByteArray → R} {i : Fin n} (only : (d.account i read).OnlyDataChanges) :
    d.committed.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := (d.after.acctOrEmpty (d.key i)).data } := by
  have live : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := fun zero =>
    only.1 ((congrArg ChainAcct.lamports only.2.1).symm.trans zero)
  rw [← d.after_survivor ok live]
  exact only.2.1

private theorem distinctSizes : GovRealm.size.toNat ≠ GovProposal.size.toNat := by decide

theorem op6 (d : Audit.OpenRealm) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  have blank := ((Realm.whoCan d).mp ok).realm.2.2
  obtain ⟨_, only, changes, _⟩ := Realm.effect d ok
  apply frame links
  intro k
  by_cases here : k = d.realm.key
  · subst k
    have wrote : d.committed.acctOrEmpty d.realm.key =
        { d.c.acctOrEmpty d.realm.key with data := d.realm.new.data } := written ok only
    have live : (d.committed.acctOrEmpty d.realm.key).lamports ≠ 0 := by rw [wrote]; exact only.1
    have size : (d.committed.acctOrEmpty d.realm.key).data.size = GovRealm.size.toNat := by
      rw [wrote]
      exact only.2.2.trans blank.2.2.1
    exact outside (fun old => distinctSizes (blank.2.2.1.symm.trans old.2.2.1))
      (fun old => (by decide : (0 : UInt32) ≠ GOV_REALM_MAGIC) (blank.2.2.2.symm.trans old.2.2.2))
      (fun now => distinctSizes (size.symm.trans now.2.1)) (extOf size (by decide) (by decide) (fun _ => live))
  exact same links (changes k fun member => here (List.mem_singleton.mp member))

/-- This is the one written realm. The recorded bound prevents wrapping. -/
private theorem increment (d : Audit.Propose) (ok : d.ok) :
    Frame d.pid d.c d.committed d.realm.key := by
  have allowed := (Proposal.whoCan d).mp ok
  have old := allowed.realm.2
  obtain ⟨_, next, _, only, _⟩ := Proposal.effect d ok
  have wrote : d.committed.acctOrEmpty d.realm.key =
      { d.c.acctOrEmpty d.realm.key with data := d.realm.new.data } := written ok only
  have now : realm d.pid d.committed d.realm.key := by
    unfold realm Percolator.Governance.Audit.IsRealm
    rw [wrote]
    exact ⟨old.1, old.2.1, only.2.2.trans old.2.2.1, (congrArg GovRealm.magic next).trans old.2.2.2⟩
  refine ⟨fun h => False.elim (distinctSizes (old.2.2.1.symm.trans h.2.2.1)),
    fun h => False.elim (distinctSizes (now.2.2.1.symm.trans h.2.1)),
    fun _ => ⟨⟨now, ?_⟩, ?_⟩, extOf now.2.2.1 (by decide) (by decide) (fun _ => now.1)⟩
  · unfold Percolator.Governance.Audit.realmAt
    rw [wrote]
    change d.realm.after.votingPeriodSlots = d.realm.before.votingPeriodSlots
    rw [next]
  have bumped : counter d.committed d.realm.key = d.realm.before.nextProposalId + 1 := by
    unfold counter
    rw [wrote]
    exact congrArg GovRealm.nextProposalId next
  rw [bumped]
  change d.realm.before.nextProposalId.toNat ≤ (d.realm.before.nextProposalId + 1).toNat
  rw [MathAuto.toNat_add_eq (by exact allowed.fits.2)]
  exact Nat.le_succ _

theorem op7 (d : Audit.Propose) (ok : d.ok) (_notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  have blank := ((Proposal.whoCan d).mp ok).proposal.2.2
  obtain ⟨_, _, only, _, changes, _⟩ := Proposal.effect d ok
  have wrote : d.committed.acctOrEmpty d.proposal.key =
      { d.c.acctOrEmpty d.proposal.key with data := d.proposal.new.data } := written ok only
  have rest (k : Pubkey) (outside : k ≠ d.proposal.key) : Frame d.pid d.c d.committed k := by
    by_cases here : k = d.realm.key
    · rw [here]
      exact increment d ok
    exact same links (changes k (by simp [here, outside]))
  have realms (k : Pubkey) (old : realm d.pid d.c k) :
      Lasts d.pid d.c d.committed k ∧ counter d.c k ≤ counter d.committed k := by
    refine (rest k ?_).count old
    intro eq
    subst k
    exact distinctSizes (old.2.2.1.symm.trans blank.2.2.1)
  refine ⟨⟨?_, .inr ⟨d, rfl, rfl, rfl, ok, ?_⟩⟩, fun k old => (realms k old).1, ?_, ?_⟩
  · intro k old
    have outside : k ≠ d.proposal.key := by
      intro eq
      subst k
      exact (by decide : (0 : UInt32) ≠ GOV_PROP_MAGIC) (blank.2.2.2.symm.trans old.2.2.2)
    obtain ⟨now, eq, state⟩ := (rest k outside).prop old
    exact ⟨now, eq, state, (realms _ (links.realmOf k old)).2⟩
  · intro k now fresh
    by_cases here : k = d.proposal.key
    · exact here
    exact absurd (links.isRecord ((rest k here).back now.2)) fresh
  · intro k shape
    by_cases here : k = d.proposal.key
    · rw [here, wrote]
      exact only.1
    have old := links.isRecord ((rest k here).back shape)
    exact ((rest k here).prop old).1.1
  · intro k
    by_cases here : k = d.proposal.key
    · subst k
      have size : (d.committed.acctOrEmpty d.proposal.key).data.size = GovProposal.size.toNat := by
        rw [wrote]
        exact only.2.2.trans blank.2.2.1
      exact extSize size (by decide) (by decide)
    exact (rest k here).ext

end Percolator.Conditional.Proofs.ReachableConstructors
