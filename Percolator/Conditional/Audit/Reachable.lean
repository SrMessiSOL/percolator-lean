import Percolator.Conditional.Audit.Numbering
import Percolator.Conditional.Audit.GovernanceVeto

/-! # Proposal identities across histories of the conditional dispatcher

The starting chain has no account owned by the program. The history includes
other programs, the passing of time and removal of unfunded accounts.
The pad byte tracks the auction. Neither it nor the status byte names the
proposal. The vote count in this layout is never used to count auction bids.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Reachable
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering

def OnChain (dep : Deployment) (c : Chain) : Prop :=
  Reached dispatch dep c ∧ dep.progId ≠ splTokenProgId

def Leads (dep : Deployment) (c z : Chain) : Prop :=
  ∃ between, HistoryPath (EntryStep dep) c between z

structure Continues (a b : GovProposal) : Prop where
  same : b = { a with passed := b.passed, pad := b.pad }
  passed : b.passed = a.passed ∨ (a.passed = 0 ∧ b.passed = 1) ∨
    (a.passed ≤ 1 ∧ b.passed = 2 ∧ a.actionKind ≠ Percolator.GovernanceModule.VETO)

/-- A realm never assigns its number twice, even over different histories
    of the other accounts between the two observations. -/
def OneProposalPerNumber : Prop := ∀ (dep : Deployment) (c z : Chain) (k j : Pubkey),
  OnChain dep c → Leads dep c z → record dep.progId c k → record dep.progId z j →
  (valueAt c k).realm = (valueAt z j).realm →
  (valueAt c k).proposalId = (valueAt z j).proposalId →
  k = j ∧ Continues (valueAt c k) (valueAt z j)

/-- In this dispatcher proposals survive even before approval and after veto. -/
def WhatPassedStays : Prop := ∀ (dep : Deployment) (c z : Chain) (k : Pubkey),
  OnChain dep c → Leads dep c z → record dep.progId c k →
  record dep.progId z k ∧ Continues (valueAt c k) (valueAt z k)

open Percolator.Conditional.Challenge.Finish in
/-- Instruction 22 can decide only on the actual proposal that the veto
    names by realm and number, however long ago that proposal was observed. -/
def AVetoHitsItsTarget : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey) (d : GovernanceVeto.Call),
  OnChain dep c → Leads dep c d.c → Stepped dep d → d.ok → record dep.progId c k →
  (valueAt c k).realm = (valueAt d.c (d.key proposal)).realm →
  (valueAt c k).proposalId = (valueAt d.c (d.key proposal)).newValue →
  d.key target = k ∧ Continues (valueAt c k) (valueAt d.c (d.key target))

/-- The three Incentives actions share a single use of a proposal number.
    Both programs see the intervening history in the distributor's model. -/
def ProposalUsedOnce : Prop := ∀ (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (a b c d : Chain) (between : List TxEntry),
    Reached entry inc a → OnChain gov a →
    Uses inc gov cfg number a b → Uses inc gov cfg number c d →
    HistoryPath (JoinedStep inc gov) b between c → False

def Promises : Prop :=
  OneProposalPerNumber ∧ WhatPassedStays ∧ AVetoHitsItsTarget ∧ ProposalUsedOnce

end Percolator.Conditional.Audit.Reachable
