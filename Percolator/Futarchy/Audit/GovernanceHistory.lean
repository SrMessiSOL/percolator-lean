import Percolator.Futarchy.Audit.Resolve
import Percolator.Governance.Impl.Propose

/-!
# Proposal history visible to Incentives

Project onto the proposal records and each realm's next number. Opening a
realm starts its counter at zero. In this projection an unused realm already
has that value. Creation uses the actual checked counter computation, with
the inputs of the realm and an unused proposal key. Settlement and veto use
the actual read and compute queries on the records in the projection.

The steps describe the net record updates, with no other creation, deletion
or modification of proposals. This is a history of these transitions. It
remains to prove that every successful call through Genesis.dispatch, every
CPI and unrelated transactions project to those steps or leave them alone.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.ProposalHistory
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.GovernanceModule (Proposed Opened proposeHandler VETO)

structure Ledger where
  next : Pubkey → UInt64
  row : Pubkey → Option GovProposal

def blank : Ledger := ⟨fun _ => 0, fun _ => none⟩

def put (s : Ledger) (k : Pubkey) (p : GovProposal) : Ledger :=
  { s with row := fun j => if j = k then some p else s.row j }

def opened (p : Proposed) (o : Opened) : GovProposal :=
  { magic := PROPOSAL, passed := 0, actionKind := p.actionKind, targetKind := p.targetKind,
    pad := 0, realm := p.realm, proposalId := p.number, targetKey := p.targetKey,
    receiptProgram := p.receiptProgram, newValue := p.newValue, votingEndSlot := o.votingEnd,
    snapshotSupply := p.supply, yesVotes := 0 }

def issue (s : Ledger) (k : Pubkey) (p : Proposed) (o : Opened) : Ledger :=
  { put s k (opened p o) with
    next := fun r => if r = p.realm then o.nextNumber else s.next r }

def settled (a : GovProposal) (v : ResultInput) (won : Bool) : GovProposal :=
  { a with
    passed := if won then PASSED else 0
    pad := if won then 0 else 1
    actionKind := v.kind
    targetKind := v.targetKind }

def cancelled (a : GovProposal) (v : VetoInput) : GovProposal :=
  { a with passed := VETOED, pad := 0, actionKind := v.kind, targetKind := v.targetKind }

def record {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) : GovProposal :=
  GovProposal.readBytes (x.acct i).data

inductive Step : Ledger → Ledger → Prop
  | create {s : Ledger} {k : Pubkey} {p : Proposed} {o : Opened} {slot : UInt64} :
      s.row k = none → p.number = s.next p.realm →
      ((proposeHandler slot).compute p slot).eval = .ok o →
      Step s (issue s k p o)
  | settle {s : Ledger} {slot : UInt64} {x : Query.Inputs (Fin Settle.count)}
      {v : ResultInput} {won : Bool} :
      s.row (x.key Settle.proposal) = some (record x Settle.proposal) →
      (settleHandler slot).read.eval x = .ok v →
      ((settleHandler slot).compute v slot).eval = .ok won →
      Step s (put s (x.key Settle.proposal) (settled (record x Settle.proposal) v won))
  | veto {s : Ledger} {slot : UInt64} {x : Query.Inputs (Fin Cancel.count)} {v : VetoInput} :
      s.row (x.key Cancel.veto) = some (record x Cancel.veto) →
      s.row (x.key Cancel.target) = some (record x Cancel.target) →
      (cancelHandler slot).read.eval x = .ok v →
      ((cancelHandler slot).compute v slot).eval = .ok () →
      Step s (put s (x.key Cancel.target) (cancelled (record x Cancel.target) v))

inductive Path : Ledger → Ledger → Prop
  | nil {s : Ledger} : Path s s
  | more {s t u : Ledger} : Path s t → Step t u → Path s u

/-- The fields that Incentives uses in SameProposal. Additionally FAIL is final. -/
structure Follows (a b : GovProposal) : Prop where
  same : b = { a with passed := b.passed, pad := b.pad }
  passed : b.passed = a.passed ∨ (a.passed = 0 ∧ b.passed = 1) ∨
    (a.passed ≤ 1 ∧ b.passed = 2 ∧ a.actionKind ≠ VETO)
  failed : a.pad ≠ 0 → b = a

end Percolator.Futarchy.ProposalHistory

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Futarchy.ProposalHistory

/-- At any two ordered points, the same realm and number select the same
    address, payload and only the allowed forward changes of status. -/
def OneProposalPerNumber : Prop := ∀ (s t : Ledger) (k j : Pubkey) (a b : GovProposal),
  Path blank s → Path s t → s.row k = some a → t.row j = some b →
  a.realm = b.realm → a.proposalId = b.proposalId → k = j ∧ Follows a b

/-- Passed proposals stay available at their own address even after veto.
    This also covers passed vetoes themselves. -/
def WhatPassedStays : Prop := ∀ (s t : Ledger) (k : Pubkey) (a : GovProposal),
  Path s t → s.row k = some a → a.passed ≠ 0 →
    ∃ b, t.row k = some b ∧ Follows a b ∧ b.passed ≠ 0

/-- The reserved FAIL flag survives every later step, even though the
    distributor sees zero in the passed byte both before and after FAIL. -/
def WhatFailedStays : Prop := ∀ (s t : Ledger) (k : Pubkey) (a : GovProposal),
  Path s t → s.row k = some a → a.pad ≠ 0 → t.row k = some a

end Percolator.Futarchy.Audit
