import Percolator.Futarchy.Impl.Execution

/-! A successful read requires a settled PASS for the exact realm and LP.
    Each route sends a fixed opcode and the original proposal. None can
    sign for a Genesis authority or forward caller-selected data. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Execution
open Percolator.Incentives (GovProposal IncentiveConfig PASSED VETOED)
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT ADD_TARGET VETO)

def ExecutionApproved : Prop := ∀ {n : Nat} (book decision proposal cfg inc : Fin n) (kind : UInt8)
    (a : Query.Inputs (Fin n)) (id : UInt64),
  let b := Book.readBytes (a.acct book).data
  let d := Decision.readBytes (a.acct decision).data
  let p := GovProposal.readBytes (a.acct proposal).data
  let c := IncentiveConfig.readBytes (a.acct cfg).data
  (approved book decision proposal cfg inc kind).eval a = .ok id →
    UInt64.ofNat a.ix.size = 1 ∧ 0 < b.phase ∧ b.distributor = a.key cfg ∧ b.incProgram = a.key inc ∧
    c.govProgram = (a.acct book).owner ∧ c.govRealm = b.dao ∧ c.mint = b.mint ∧
    p.realm = b.dao ∧ d.realm = b.dao ∧ d.pool = b.pool ∧ d.proposal = a.key proposal ∧
    d.proposalId = p.proposalId ∧ 0 < p.votingEndSlot ∧ d.endSlot = p.votingEndSlot ∧
    d.coveredThrough = p.votingEndSlot ∧ d.liquidityGap = 0 ∧ d.outcome = 1 ∧
    p.passed = PASSED ∧ p.pad = 0 ∧ p.actionKind = kind ∧ id = p.proposalId

def ExecutionRevoked : Prop := ∀ {n : Nat} (veto original : Fin n) (kind : UInt8)
    (a : Query.Inputs (Fin n)),
  let v := GovProposal.readBytes (a.acct veto).data
  let p := GovProposal.readBytes (a.acct original).data
  (revoked veto original kind).eval a = .ok () →
    v.realm = p.realm ∧ v.targetKey = a.key original ∧ v.newValue = p.proposalId ∧
    p.passed = VETOED ∧ p.pad = 0 ∧ p.actionKind = kind

open Execution.Rate in
def ExecutionRate : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := applyRate slot
  h.read = approved book decision proposal cfg inc SET_RATE ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 400 8 (p.slot inc) (.u8 4 .nil)
      (.cons cfg true false <| .cons proposal false false <| .cons mark true false <|
       .cons payer true true <| .cons system false false <| .nil) none p

open Execution.Weight in
def ExecutionWeight : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := applyWeight slot
  h.read = (do
      let id ← approved book decision proposal cfg inc SET_WEIGHT
      Query.check (← Query.same (GovProposal.q.targetKey proposal) (.account target)) refused
      return id) ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 472 8 (p.slot inc) (.u8 12 .nil)
      (.cons cfg true false <| .cons proposal false false <| .cons mark true false <|
       .cons payer true true <| .cons system false false <| .cons target true false <| .nil) none p

open Execution.NewTarget in
def ExecutionNewTarget : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := addTarget slot
  h.read = (do
      let id ← approved book decision proposal cfg inc ADD_TARGET
      Query.check (← Query.same (GovProposal.q.targetKey proposal) (.account rewarded)) refused
      return id) ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 472 8 (p.slot inc) (.u8 9 .nil)
      (.cons cfg true false <| .cons proposal false false <| .cons payer true true <|
       .cons system false false <| .cons target true false <| .cons rewarded false false <| .nil) none p

open Execution.UndoRate in
def ExecutionUndoRate : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := revokeRate slot
  h.read = (do
      let id ← approved book decision proposal cfg inc VETO
      revoked proposal original SET_RATE
      return id) ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 184 8 (p.slot inc) (.u8 8 .nil)
      (.cons cfg true false <| .cons original false false <| .nil) none p

open Execution.UndoWeight in
def ExecutionUndoWeight : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := revokeWeight slot
  h.read = (do
      let id ← approved book decision proposal cfg inc VETO
      revoked proposal original SET_WEIGHT
      Query.check (← Query.same (GovProposal.q.targetKey original) (.account target)) refused
      return id) ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 256 8 (p.slot inc) (.u8 10 .nil)
      (.cons cfg true false <| .cons original false false <| .cons target true false <| .nil) none p

open Execution.UndoAdd in
def ExecutionUndoAdd : Prop := ∀ (slot id : UInt64) (p : Query.Cursor (Fin count)),
  let h := revokeTarget slot
  h.read = (do
      let id ← approved book decision proposal cfg inc VETO
      revoked proposal original ADD_TARGET
      return id) ∧
  h.after id slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 328 8 (p.slot inc) (.u8 11 .nil)
      (.cons cfg true false <| .cons original false false <| .cons target true false <|
       .cons refund true false <| .nil) none p

def ExecutionBounds : Prop :=
  (∀ t, (applyRate t).toUpdateN.Bounded ∧ (applyRate t).toUpdateN.Safe) ∧
  (∀ t, (applyWeight t).toUpdateN.Bounded ∧ (applyWeight t).toUpdateN.Safe) ∧
  (∀ t, (addTarget t).toUpdateN.Bounded ∧ (addTarget t).toUpdateN.Safe) ∧
  (∀ t, (revokeRate t).toUpdateN.Bounded ∧ (revokeRate t).toUpdateN.Safe) ∧
  (∀ t, (revokeWeight t).toUpdateN.Bounded ∧ (revokeWeight t).toUpdateN.Safe) ∧
  (∀ t, (revokeTarget t).toUpdateN.Bounded ∧ (revokeTarget t).toUpdateN.Safe)

end Percolator.Futarchy.Audit
