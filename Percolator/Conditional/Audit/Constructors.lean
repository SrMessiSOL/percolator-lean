import Percolator.Conditional.Program
import Percolator.Governance.Audit.OpenRealm
import Percolator.Governance.Audit.Propose

/-!
# The original realm and proposal on the conditional entry (6 and 7)

The coin and the period are fixed when the realm opens. The original
vault is retained for compatibility. No instruction in this table locks
a stake to count its votes. Opening a proposal consumes one number,
without spending any of the reward or setting the approval byte.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule
open Percolator.Governance.Audit (vaultSeeds OnlyFor IsKind)

svm_call OpenRealm accounts GovernanceModule.OpenRealm entry Percolator.Conditional.dispatch opcode 6
  records realm : GovRealm
svm_call Propose accounts GovernanceModule.Propose entry Percolator.Conditional.dispatch opcode 7
  records realm : GovRealm, proposal : GovProposal

def OpenRealm.period (d : OpenRealm) : UInt64 := byteArrayReadU64 d.ix 1

structure OpenRealm.Allowed (d : OpenRealm) : Prop where
  accounts : d.metas.length = 4 ∧ d.Distinct
  data : 9 ≤ d.ix.size ∧ 0 < d.period
  /-- An unused account of this program that signs, so nobody can open a realm in the account of somebody else. -/
  realm : d.realm.signed ∧ d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size 0
  mint : NobodyCanFreeze d.mint.old
  vault : OnlyFor d.vault.old d.mint.key d.authority.key
  /-- Only this program can sign for the owner of the vault, and each realm has its own. So two realms never share a
  vault. -/
  authority : AtCanonical (vaultSeeds d.realm.key) d.pid d.authority.key

/-- 1. A realm can be opened exactly when this holds. -/
def OpenRealm.WhoCan : Prop := ∀ d : OpenRealm, d.ok ↔ d.Allowed

/-- Only the new realm changes. Its first proposal will receive number zero. -/
def OpenRealm.Effect : Prop := ∀ d : OpenRealm, d.ok →
  (∃ bump, CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key bump ∧ d.realm.after =
    { magic := GOV_REALM_MAGIC, escAuthBump := bump, mint := d.mint.key, votingPeriodSlots := d.period
      nextProposalId := 0, escrowVault := d.vault.key }) ∧
  d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key] ∧ d.calls = []

def OpenRealmPromises : Prop := OpenRealm.WhoCan ∧ OpenRealm.Effect

structure Propose.Allowed (d : Propose) : Prop where
  accounts : d.metas.length = 3 ∧ d.Distinct
  data : 75 ≤ d.ix.size ∧ IsKind (byteArrayRead d.ix 1)
  realm : d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC
  /-- An unused account of this program that signs, so nobody can write over the proposal of somebody else. -/
  proposal : d.proposal.signed ∧ d.proposal.writable ∧ IsRecord d.proposal.old d.pid GovProposal.size 0
  mint : d.realm.before.mint = d.mint.key ∧ 82 ≤ d.mint.old.data.size ∧ 0 < d.mint.old.splSupply
  /-- The end of the vote does not wrap past the largest slot, and the numbers of proposals do not start again. -/
  fits : d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64 ∧
    d.realm.before.nextProposalId.toNat + 1 < 2 ^ 64

/-- 1. A proposal can be opened exactly when this holds. -/
def Propose.WhoCan : Prop := ∀ d : Propose, d.ok ↔ d.Allowed

/-- Only the new proposal and its realm's next number change. -/
def Propose.Effect : Prop := ∀ d : Propose, d.ok →
  d.proposal.after =
    { magic := GOV_PROP_MAGIC, passed := 0, realm := d.realm.key, proposalId := d.realm.before.nextProposalId
      actionKind := byteArrayRead d.ix 1, targetKind := byteArrayRead d.ix 2, newValue := byteArrayReadU64 d.ix 3
      targetKey := byteArrayReadPubkey d.ix 11, receiptProgram := byteArrayReadPubkey d.ix 43
      votingEndSlot := d.c.slot + d.realm.before.votingPeriodSlots, snapshotSupply := d.mint.old.splSupply
      yesVotes := 0 } ∧
  d.realm.after = { d.realm.before with nextProposalId := d.realm.before.nextProposalId + 1 } ∧
  d.proposal.OnlyDataChanges ∧ d.realm.OnlyDataChanges ∧ d.OnlyChanges [d.realm.key, d.proposal.key] ∧ d.calls = []

def ProposePromises : Prop := Propose.WhoCan ∧ Propose.Effect

end Percolator.Conditional.Audit
