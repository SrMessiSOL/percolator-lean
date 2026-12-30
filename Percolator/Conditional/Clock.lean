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
    Query (Fin n) 1 Bool := do
  check (← same (.account mark) (Session.q.original original)) invalid
  let bytes ← Query.size mark
  Query.branch (bytes == 0)
    (do
      requireKeyEqConst (.owner mark) systemProgId invalid
      return false)
    (do
      check (bytes == AppliedProposal.size) invalid
      check (← same (.owner mark) (Terms.q.incProgram terms)) invalid
      check ((← tag mark 0) == AppliedProposal.marker) invalid
      check (← same (AppliedProposal.q.cfg mark) (.account inc)) invalid
      check (← same (AppliedProposal.q.proposalKey mark) (.account target)) invalid
      check ((← AppliedProposal.q.proposalId mark) == (← Session.q.number original)) invalid
      return true)

structure Pending where
  number : UInt64
  epoch : UInt64
  existsRecord : Bool

@[inline] def targetPlan {n : Nat} (terms original target inc watch : Fin n)
    (kind : UInt8) : Query (Fin n) 1 Pending := do
  let linked ← Query.branch (kind == ADD_TARGET)
    (same (.account watch) (Session.q.original original))
    (same (GovProposal.q.targetKey target) (.account watch))
  check linked invalid
  let bytes ← Query.size watch
  Query.branch (bytes == 0)
    (do
      requireKeyEqConst (.owner watch) systemProgId invalid
      return ⟨0, 0, false⟩)
    (do
      check (bytes == IncentiveTarget.size) invalid
      check (← same (.owner watch) (Terms.q.incProgram terms)) invalid
      check ((← tag watch 0) == IncentiveTarget.marker) invalid
      check (← same (IncentiveTarget.q.cfg watch) (.account inc)) invalid
      let bound ← same (GovProposal.q.targetKey target) (IncentiveTarget.q.targetKey watch)
      check (kind == SET_WEIGHT || bound) invalid
      return ⟨← IncentiveTarget.q.pendingPropId watch, ← IncentiveTarget.q.pendingActivateEpoch watch, true⟩)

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
  let plan : Pending ← Query.branch (kind == SET_RATE)
    (do return ⟨← IncentiveConfig.q.pendingMintPropId inc,
      ← IncentiveConfig.q.pendingMintActivateEpoch inc, true⟩)
    (targetPlan terms original target inc watch kind)
  let applied ← Query.branch (kind == ADD_TARGET)
    (Query.pure plan.existsRecord)
    (wasApplied terms original target inc mark)
  let scheduled := plan.number == number && plan.epoch != 0
  let deadline ← Session.q.deadline original
  Query.branch scheduled
    (do
      let span ← Query.mulDiv plan.epoch len 1
      let limit ← Query.add (← IncentiveConfig.q.genesisSlot inc) span
      return ⟨limit, true⟩)
    (do
      -- A newer plan cannot be revoked by this decision. A consumed
      -- activation, a replaced plan or a removed target is terminal.
      let ended := applied || plan.number > number || (kind == SET_WEIGHT && !plan.existsRecord)
      return ⟨if ended then 0 else deadline, false⟩)

end Percolator.Conditional.VetoClock
