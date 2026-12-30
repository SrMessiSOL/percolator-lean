import Percolator.Governance.Impl.Layout
import Percolator.Conditional.Layout

/-!
# Exclusive deadline for a veto

Incentives schedules rate changes on the distributor and weight changes
and additions on the target. A different pending proposal cannot supply
the activation epoch for this decision. Until this proposal is scheduled
the original application deadline applies.
-/
set_option autoImplicit false

namespace Percolator.Conditional.VetoClock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.Incentives
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT ADD_TARGET)

structure Timing where
  slotLimit : UInt64
  scheduled : Bool

abbrev invalid := Err.invalidAccountData

/-- For a rate or weight the canonical INCA account persists through
    the application window. OpenPool can clear the pending epoch while
    leaving the ID in place, including the valid first ID zero. -/
@[inline] def wasApplied {n : Nat} (terms original target inc mark : Fin n) :
    Query (Fin n) 1 UInt64 := do
  check (← same (.account mark) (Session.q.original original)) invalid
  let bytes ← Query.size mark
  Query.branch (bytes == 0)
    (do
      requireKeyEqConst (.owner mark) systemProgId invalid
      return 0)
    (do
      check (bytes == AppliedProposal.size) invalid
      check (← same (.owner mark) (Terms.q.incProgram terms)) invalid
      check ((← tag mark 0) == AppliedProposal.marker) invalid
      check (← same (AppliedProposal.q.cfg mark) (.account inc)) invalid
      check (← same (AppliedProposal.q.proposalKey mark) (.account target)) invalid
      check ((← AppliedProposal.q.proposalId mark) == (← Session.q.number original)) invalid
      return 1)

/-- Code 0 means delivery is impossible, 1 is still awaiting scheduling.
    Real activation epochs are strictly larger than 1 by the delay check.
    Keep branch results to one word for lean-svm's strict replay. -/
@[noinline] def code (id pending epoch applied : UInt64) : UInt64 :=
  if pending == id && epoch != 0 then epoch
  else if pending > id || applied != 0 then 0 else 1

@[noinline] def linkedKey (kind : UInt8) (addition weight : Bool) : Bool :=
  if kind == ADD_TARGET then addition else weight

@[noinline] def observe (kind : UInt8) (bound : Bool) : Bool :=
  if kind == ADD_TARGET then bound else true

@[noinline] def absent (kind : UInt8) : UInt64 := if kind == ADD_TARGET then 1 else 0

@[inline] def targetPlan {n : Nat} (terms original target inc watch : Fin n)
    (kind : UInt8) (number applied : UInt64) : Query (Fin n) 1 UInt64 := do
  let added ← same (.account watch) (Session.q.original original)
  let weight ← same (GovProposal.q.targetKey target) (.account watch)
  check (linkedKey kind added weight) invalid
  let bytes ← Query.size watch
  Query.branch (bytes == 0)
    (do
      requireKeyEqConst (.owner watch) systemProgId invalid
      return absent kind)
    (do
      check (bytes == IncentiveTarget.size) invalid
      check (← same (.owner watch) (Terms.q.incProgram terms)) invalid
      check ((← tag watch 0) == IncentiveTarget.marker) invalid
      check (← same (IncentiveTarget.q.cfg watch) (.account inc)) invalid
      let bound ← same (GovProposal.q.targetKey target) (IncentiveTarget.q.targetKey watch)
      check (observe kind bound) invalid
      return code number (← IncentiveTarget.q.pendingPropId watch) (← IncentiveTarget.q.pendingActivateEpoch watch) applied)

@[noinline] def activation (c : UInt64) : UInt64 := if c > 1 then c else 0

@[noinline] def limitFor (c active deadline : UInt64) : UInt64 :=
  if c == 1 then deadline else if c == 0 then 0 else active

/-- Caller specs validate Terms, Session and the approved GVRP record.
    The distributor and the optional target are owned by another program.
    Check their layouts and identities before reading their contents. -/
@[inline] def timing {n : Nat} (terms original target inc watch mark : Fin n) :
    Query (Fin n) 1 Timing := do
  check (← same (Session.q.terms original) (.account terms)) invalid
  check (← same (Session.q.proposal original) (.account target)) invalid
  check ((← Session.q.outcome original) == 1) invalid
  check (← same (GovProposal.q.realm target) (Terms.q.realm terms)) invalid
  check ((← GovProposal.q.passed target) == PASSED) invalid
  let number ← Session.q.number original
  check ((← GovProposal.q.proposalId target) == number) invalid
  let kind ← GovProposal.q.actionKind target
  check (kind <= SET_RATE) invalid
  check (← same (.account inc) (Terms.q.incentives terms)) invalid
  check (← same (.owner inc) (Terms.q.incProgram terms)) invalid
  check ((← Query.size inc) == IncentiveConfig.size) invalid
  check ((← tag inc 0) == IncentiveConfig.marker) invalid
  check (← same (IncentiveConfig.q.govProgram inc) .program) invalid
  check (← same (IncentiveConfig.q.govRealm inc) (Terms.q.realm terms)) invalid
  let len ← IncentiveConfig.q.epochLenSlots inc
  let expected ← Terms.q.epoch terms
  check (len > 0 && len == expected) invalid
  check ((← IncentiveConfig.q.activationDelayEpochs inc) == (← Terms.q.delay terms)) invalid
  check ((← Terms.q.delay terms) > 1) invalid
  let applied ← Query.branch (kind == ADD_TARGET)
    (Query.pure 1)
    (wasApplied terms original target inc mark)
  let c ← Query.branch (kind == SET_RATE)
    (do
      let pending ← IncentiveConfig.q.pendingMintPropId inc
      let epoch ← IncentiveConfig.q.pendingMintActivateEpoch inc
      return code number pending epoch applied)
    (targetPlan terms original target inc watch kind number applied)
  let deadline ← Session.q.deadline original
  let span ← Query.mulDiv (activation c) len 1
  let active ← Query.add (← IncentiveConfig.q.genesisSlot inc) span
  return ⟨limitFor c active deadline, c > 1⟩

end Percolator.Conditional.VetoClock
