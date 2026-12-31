import Percolator.Conditional.Proofs.ReachableStep
import Percolator.Conditional.Proofs.ReachableHistory

/-! # The reachable-history promises instantiated with the actual dispatcher -/
set_option autoImplicit false
namespace Percolator.Conditional.Proofs.Reachable
open LeanSVM LeanSVM.Verify Percolator.Incentives
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Audit.Reachable
open Percolator.Conditional.Proofs.ReachableFrame

variable {gov : Deployment} {c m z : Chain} {between : List TxEntry}

theorem change {e : TxEntry} (start : OnChain gov c) (links : Linked gov.progId c)
    (step : EntryStep gov c e m) : Change gov.progId c m :=
  Projection.change ReachableStep.delta start links step

theorem follow (start : OnChain gov c) (built : Built gov.progId c) (links : Linked gov.progId c)
    (path : HistoryPath (EntryStep gov) c between z) : Forward gov.progId c z :=
  Projection.follow ReachableStep.delta start built links path

theorem built (start : OnChain gov c) : Built gov.progId c ∧ Linked gov.progId c :=
  Projection.built ReachableStep.delta start

theorem along (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    Forward gov.progId c z :=
  Projection.along ReachableStep.delta start path

theorem keeps (start : OnChain gov c) (path : HistoryPath (EntryStep gov) c between z) :
    GovernanceKeeps gov.progId c z :=
  Projection.keeps ReachableStep.delta start path

theorem whatPassedStays : WhatPassedStays :=
  Projection.whatPassedStays ReachableStep.delta

theorem oneProposalPerNumber : OneProposalPerNumber :=
  Projection.oneProposalPerNumber ReachableStep.delta

theorem aVetoHitsItsTarget : AVetoHitsItsTarget :=
  Projection.aVetoHitsItsTarget ReachableStep.delta

theorem governed {inc : Deployment} (start : OnChain gov c)
    (path : HistoryPath (JoinedStep inc gov) c between z) :
    HistoryPath (GovernedStep inc gov.progId) c between z :=
  Projection.governed ReachableStep.delta start path

theorem proposalUsedOnce : Audit.Reachable.ProposalUsedOnce :=
  Projection.proposalUsedOnce ReachableStep.delta

theorem promises : Audit.Reachable.Promises :=
  ⟨oneProposalPerNumber, whatPassedStays, aVetoHitsItsTarget, proposalUsedOnce⟩

#print axioms promises

end Percolator.Conditional.Proofs.Reachable
