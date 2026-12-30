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

@[noinline] def matchingEpoch (number pending epoch : UInt64) : UInt64 :=
  if pending == number then epoch else 0

/-- The watch address is pinned when the original session is opened.
    An ADD_TARGET can still be awaiting account creation. In that case
    there is no record to inspect, even if the address was prefunded. -/
@[inline] def targetEpoch {n : Nat} (terms original target inc watch : Fin n)
    (kind : UInt8) (number : UInt64) : Query (Fin n) 1 UInt64 := do
  check (← same (.account watch) (Session.q.original original)) invalid
  let bytes ← Query.size watch
  Query.branch (kind == ADD_TARGET && bytes == 0)
    (do
      requireKeyEqConst (.owner watch) systemProgId invalid
      return 0)
    (do
      check (bytes == IncentiveTarget.size) invalid
      check (← same (.owner watch) (Terms.q.incProgram terms)) invalid
      check ((← tag watch 0) == IncentiveTarget.marker) invalid
      check (← same (IncentiveTarget.q.cfg watch) (.account inc)) invalid
      let bound ← Query.branch (kind == SET_WEIGHT)
        (same (GovProposal.q.targetKey target) (.account watch))
        (same (GovProposal.q.targetKey target) (IncentiveTarget.q.targetKey watch))
      check bound invalid
      return matchingEpoch number (← IncentiveTarget.q.pendingPropId watch)
        (← IncentiveTarget.q.pendingActivateEpoch watch))

/-- Caller specs validate Terms, Session and the approved GVRP record.
    The distributor and the optional target are owned by another program.
    Check their layouts and identities before reading their contents. -/
@[inline] def timing {n : Nat} (terms original target inc watch : Fin n) :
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
  let epoch ← Query.branch (kind == SET_RATE)
    (do
      let pending ← IncentiveConfig.q.pendingMintPropId inc
      return matchingEpoch number pending (← IncentiveConfig.q.pendingMintActivateEpoch inc))
    (targetEpoch terms original target inc watch kind number)
  Query.branch (epoch > 0)
    (do
      let span ← Query.mulDiv epoch len 1
      let limit ← Query.add (← IncentiveConfig.q.genesisSlot inc) span
      return ⟨limit, true⟩)
    (do return ⟨← Session.q.deadline original, false⟩)

end Percolator.Conditional.VetoClock
