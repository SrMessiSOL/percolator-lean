import Percolator.Futarchy.Impl.GenesisBook
import LeanSVM.Verify.DslBoundCpiExt

/-! Execute settled decisions through the elected Incentives program.
    The caller supplies the accounts and rent. Only the original GVRP
    supplies economic terms. The distributor owns timing and replay state. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis.Execution
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt
open Percolator.Incentives (GovProposal IncentiveConfig PASSED VETOED)
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT ADD_TARGET VETO)

/-- The decision keeps its pool binding when the LP is released. Do not
    require the pool to be idle or still pointing to this proposal. -/
@[inline] def approved {n : Nat} (book decision proposal cfg inc : Fin n) (kind : UInt8) :
    Query (Fin n) 1 UInt64 := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check (0 < (← Book.q.phase book)) refused
  check (← same (Book.q.distributor book) (.account cfg)) refused
  check (← same (Book.q.incProgram book) (.account inc)) refused
  check (← same (IncentiveConfig.q.govProgram cfg) (.owner book)) refused
  check (← same (IncentiveConfig.q.govRealm cfg) (Book.q.dao book)) refused
  check (← same (IncentiveConfig.q.mint cfg) (Book.q.mint book)) refused
  check (← same (GovProposal.q.realm proposal) (Book.q.dao book)) refused
  check (← same (Decision.q.realm decision) (Book.q.dao book)) refused
  check (← same (Decision.q.pool decision) (Book.q.pool book)) refused
  check (← same (Decision.q.proposal decision) (.account proposal)) refused
  let id ← GovProposal.q.proposalId proposal
  check ((← Decision.q.proposalId decision) == id) refused
  let deadline ← GovProposal.q.votingEndSlot proposal
  check (0 < deadline) refused
  check ((← Decision.q.endSlot decision) == deadline) refused
  check ((← Decision.q.coveredThrough decision) == deadline) refused
  check ((← Decision.q.liquidityGap decision) == 0) refused
  check ((← Decision.q.outcome decision) == 1) refused
  check ((← GovProposal.q.passed proposal) == PASSED) refused
  check ((← GovProposal.q.pad proposal) == 0) refused
  check ((← GovProposal.q.actionKind proposal) == kind) refused
  return id

/-- Op 1 marks the original proposal. A pending change also requires the
    matching distributor call. Submit the pair in the same transaction. -/
@[inline] def revoked {n : Nat} (veto original : Fin n) (kind : UInt8) :
    Query (Fin n) 1 Unit := do
  check (← same (GovProposal.q.realm veto) (GovProposal.q.realm original)) refused
  check (← same (GovProposal.q.targetKey veto) (.account original)) refused
  check ((← GovProposal.q.newValue veto) == (← GovProposal.q.proposalId original)) refused
  check ((← GovProposal.q.passed original) == VETOED) refused
  check ((← GovProposal.q.pad original) == 0) refused
  check ((← GovProposal.q.actionKind original) == kind) refused

@[inline] def configSpec {n : Nat} (inc : Fin n) : AccountSpec (Fin n) :=
  {IncentiveConfig.account (ι := Fin n) {writable := true} with owner := .account inc}

accounts Rate := book, decision, proposal, cfg, inc, mark, payer, system

open Rate in
@[inline] def applyRateCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 400 8
    (fun _ _ _ => .u8 4 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons proposal false false <| .cons mark true false <|
      .cons payer true true <| .cons system false false <| .nil)

open Rate in
@[inline] def applyRate (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (mark, {writable := true}), (payer, {signer := true, writable := true})]
  errAlias := Err.invalidArgument
  read := approved book decision proposal cfg inc SET_RATE
  compute := fun _ _ => pure ()
  fields := nofun
  after := applyRateCall.toAfter
  event := fun id slot _ => ⟨45, id, slot, 4, 0⟩

accounts Weight := book, decision, proposal, cfg, inc, mark, payer, system, target

open Weight in
@[inline] def applyWeightCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 472 8
    (fun _ _ _ => .u8 12 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons proposal false false <| .cons mark true false <|
      .cons payer true true <| .cons system false false <| .cons target true false <| .nil)

open Weight in
@[inline] def applyWeight (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (mark, {writable := true}), (payer, {signer := true, writable := true}), (target, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    let id ← approved book decision proposal cfg inc SET_WEIGHT
    check (← same (GovProposal.q.targetKey proposal) (.account target)) refused
    return id
  compute := fun _ _ => pure ()
  fields := nofun
  after := applyWeightCall.toAfter
  event := fun id slot _ => ⟨46, id, slot, 12, 0⟩

accounts NewTarget := book, decision, proposal, cfg, inc, payer, system, target, rewarded

open NewTarget in
@[inline] def addTargetCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 472 8
    (fun _ _ _ => .u8 9 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons proposal false false <| .cons payer true true <|
      .cons system false false <| .cons target true false <| .cons rewarded false false <| .nil)

open NewTarget in
@[inline] def addTarget (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (payer, {signer := true, writable := true}), (target, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    let id ← approved book decision proposal cfg inc ADD_TARGET
    check (← same (GovProposal.q.targetKey proposal) (.account rewarded)) refused
    return id
  compute := fun _ _ => pure ()
  fields := nofun
  after := addTargetCall.toAfter
  event := fun id slot _ => ⟨47, id, slot, 9, 0⟩

accounts UndoRate := book, decision, proposal, cfg, inc, original

open UndoRate in
@[inline] def revokeRateCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 184 8
    (fun _ _ _ => .u8 8 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons original false false <| .nil)

open UndoRate in
@[inline] def revokeRate (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (original, proposalSpec false)]
  errAlias := Err.invalidArgument
  read := do
    let id ← approved book decision proposal cfg inc VETO
    revoked proposal original SET_RATE
    return id
  compute := fun _ _ => pure ()
  fields := nofun
  after := revokeRateCall.toAfter
  event := fun id slot _ => ⟨48, id, slot, 8, 0⟩

accounts UndoWeight := book, decision, proposal, cfg, inc, original, target

open UndoWeight in
@[inline] def revokeWeightCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 256 8
    (fun _ _ _ => .u8 10 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons original false false <| .cons target true false <| .nil)

open UndoWeight in
@[inline] def revokeWeight (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (original, proposalSpec false), (target, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    let id ← approved book decision proposal cfg inc VETO
    revoked proposal original SET_WEIGHT
    check (← same (GovProposal.q.targetKey original) (.account target)) refused
    return id
  compute := fun _ _ => pure ()
  fields := nofun
  after := revokeWeightCall.toAfter
  event := fun id slot _ => ⟨49, id, slot, 10, 0⟩

accounts UndoAdd := book, decision, proposal, cfg, inc, original, target, refund

open UndoAdd in
@[inline] def revokeTargetCall : BoundCpiSpecExt (Fin count) UInt64 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 328 8
    (fun _ _ _ => .u8 11 .nil)
    (fun _ _ _ => .cons cfg true false <| .cons original false false <| .cons target true false <|
      .cons refund true false <| .nil)

open UndoAdd in
@[inline] def revokeTarget (_ : UInt64) : Handler 0 (Fin count) 1 UInt64 Unit where
  targets := nofun
  specs := [(book, Book.account {}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (cfg, configSpec inc),
    (original, proposalSpec false), (target, {writable := true}), (refund, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    let id ← approved book decision proposal cfg inc VETO
    revoked proposal original ADD_TARGET
    return id
  compute := fun _ _ => pure ()
  fields := nofun
  after := revokeTargetCall.toAfter
  event := fun id slot _ => ⟨50, id, slot, 11, 0⟩

end Percolator.Futarchy.Genesis.Execution
