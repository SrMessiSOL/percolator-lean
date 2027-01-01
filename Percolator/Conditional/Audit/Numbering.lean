import Percolator.Conditional.Audit.Constructors
import Percolator.Incentives.Audit.History

/-!
# Governance records seen by Incentives

A trace projects the calls onto the distributor, the realm counter and
its GVRP records. Split a nested call at its entry to Incentives. In
particular a veto may write its result before calling Incentives.

The projection obligations are explicit. A new record must come from
a successful instruction 7. A retained record may have its status and
padding rewritten, but an auction never writes a vote count. An existing
realm's counter must not go backwards. No uniqueness property or value
of the newly issued number is supplied by the caller.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Numbering
open LeanSVM LeanSVM.Verify Percolator.Incentives

def record (gov : Pubkey) (c : Chain) (k : Pubkey) :=
  IsRecord (c.acctOrEmpty k) gov GovProposal.size PROPOSAL

def valueAt (c : Chain) (k : Pubkey) : GovProposal :=
  GovProposal.readBytes (c.acctOrEmpty k).data

def counter (c : Chain) (k : Pubkey) : UInt64 :=
  (Percolator.GovernanceModule.GovRealm.readBytes (c.acctOrEmpty k).data).nextProposalId

inductive Status (a : GovProposal) : UInt8 → Prop where
  | same : Status a a.passed
  | approve (was : a.passed = 0) : Status a 1
  | revoke (was : a.passed = 1) (original : a.actionKind ≠ Percolator.GovernanceModule.VETO) : Status a 2

structure Delta (gov : Pubkey) (c m : Chain) : Prop where
  retained : ∀ k, record gov c k → record gov m k ∧
    valueAt m k = { valueAt c k with passed := (valueAt m k).passed, pad := (valueAt m k).pad } ∧
    Status (valueAt c k) (valueAt m k).passed ∧
    counter c (valueAt c k).realm ≤ counter m (valueAt c k).realm
  issued : (∀ k, record gov m k → record gov c k) ∨
    ∃ d : Propose, d.pid = gov ∧ d.c = c ∧ d.committed = m ∧ d.ok ∧
      ∀ k, record gov m k → ¬record gov c k → k = d.proposal.key

inductive Built (gov : Pubkey) : Chain → Prop where
  | empty {c} (none : ∀ k, ¬ record gov c k) : Built gov c
  | more {c m} (prev : Built gov c) (step : Delta gov c m) : Built gov m

inductive Trace (inc : Deployment) (gov : Pubkey) : Chain → List TxEntry → Chain → Prop where
  | nil (c) : Trace inc gov c [] c
  | run {c m z e es} (step : EntryStep inc c e m) (delta : Delta gov c m)
      (rest : Trace inc gov m es z) : Trace inc gov c (e :: es) z
  | time {c m z es} (slot : c.slot.toNat ≤ m.slot.toNat) (eq : m.accts = c.accts)
      (rest : Trace inc gov m es z) : Trace inc gov c es z
  | reap {c z es} (delta : Delta gov c (reapZeroLamportAccounts c))
      (rest : Trace inc gov (reapZeroLamportAccounts c) es z) : Trace inc gov c es z

def Once : Prop := ∀ (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (a b c d : Chain) (between : List TxEntry),
    Reached entry inc a → Built gov.progId a → Delta gov.progId a b →
    Uses inc gov cfg number a b → Uses inc gov cfg number c d →
    Trace inc gov.progId b between c → False

end Percolator.Conditional.Audit.Numbering
