import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBranch
import Percolator.Incentives.Records

/-!
# Settlement of a decision market

The market must publish both integer TWAPs over the same time interval, in the same units.
Only this program owns the records. There is no price, result or authority in the instruction.
The producer of the observations and its coverage proof are separate work.
-/
set_option autoImplicit false

namespace Percolator.Futarchy
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)
open Percolator.GovernanceModule (VETO)

/-- A market's final observation. A gap on either side is sticky over the whole interval.
    Outcome 0 is unsettled, 1 is PASS, 2 is FAIL. -/
svm_struct Decision marker "FDEC" where
  | outcome : u8 @ 4
  | liquidityGap : u8 @ 5
  | reserved : u16 @ 6
  | proposal : pubkey @ 8
  | realm : pubkey @ 40
  | proposalId : u64 @ 72
  | endSlot : u64 @ 80
  | passLow : u64 @ 88
  | failLow : u64 @ 96
  | coveredThrough : u64 @ 104
  | passHigh : u64 @ 112
  | failHigh : u64 @ 120
  | pool : pubkey @ 128
  | lockedCoin : u64 @ 160

/-- The oracle rounds each TWAP before settlement. Compare its full 128 bits, high word first.
    There is no premium, multiplication or division in the decision. -/
@[inline] def wins (ph pl fh fl : UInt64) (gap : UInt8) : Bool :=
  gap == 0 && (fh != 0 || fl != 0) && (ph > fh || (ph == fh && pl > fl))

/-- The distributor only executes a GVRP with passed = 1. Byte 7 is reserved by Incentives.
    This provider sets it to 1 on FAIL so even a second observation cannot reopen the proposal. -/
@[inline] def proposalSpec {ι : Type} (write : Bool) : AccountSpec ι where
  writable := write
  owner := .program
  minSize := GovProposal.size
  exactSize := some GovProposal.size
  tag := some (0, PROPOSAL)
  errTag := Err.invalidAccountData

abbrev refused := Err.invalidAccountData

structure ResultInput where
  kind : UInt8
  targetKind : UInt8
  number : UInt64
  endSlot : UInt64
  passHigh : UInt64
  passLow : UInt64
  failHigh : UInt64
  failLow : UInt64
  gap : UInt8

accounts Settle := proposal, market

open Settle in
/-- Op 0, [proposal W, market W]. The last observation must cover exactly the voting window. -/
@[inline] def settleHandler (_ : UInt64) : Handler 2 (Fin count) 1 ResultInput Bool where
  targets := DslBranch.vec2 proposal market
  specs := [(proposal, proposalSpec true), (market, Decision.account {writable := true})]
  distinct := [(proposal, market)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← lamports proposal) != 0) refused
    check ((← lamports market) != 0) refused
    check ((← GovProposal.q.passed proposal) == 0) refused
    check ((← GovProposal.q.pad proposal) == 0) refused
    check ((← Decision.q.outcome market) == 0) refused
    check (((← word market 0) >>> 48) == 0) refused
    check (← same (Decision.q.proposal market) (.account proposal)) refused
    check (← same (Decision.q.realm market) (GovProposal.q.realm proposal)) refused
    let number ← GovProposal.q.proposalId proposal
    check ((← Decision.q.proposalId market) == number) refused
    let deadline ← GovProposal.q.votingEndSlot proposal
    check (deadline > 0) refused
    check ((← Decision.q.endSlot market) == deadline) refused
    check ((← Decision.q.coveredThrough market) == deadline) refused
    let kind ← GovProposal.q.actionKind proposal
    check (kind <= VETO) refused
    let gap ← Decision.q.liquidityGap market
    check (gap <= 1) refused
    return ⟨kind, ← GovProposal.q.targetKind proposal, number, deadline,
      ← Decision.q.passHigh market, ← Decision.q.passLow market,
      ← Decision.q.failHigh market, ← Decision.q.failLow market, gap⟩
  compute := fun v slot => do
    Scalar.require (v.endSlot <= slot) refused
    return wins v.passHigh v.passLow v.failHigh v.failLow v.gap
  fields := fun i v _ won => DslBranch.vec2
    (GovProposal.set [.word0 PROPOSAL (if won then PASSED else 0) v.kind v.targetKind (if won then 0 else 1)])
    (Decision.set [.header (if won then 1 else 2) v.gap 0]) i
  event := fun v _ won => ⟨0, v.number, if won then 1 else 2, v.endSlot, v.gap.toUInt64⟩

accounts Cancel := veto, target

structure VetoInput where
  kind : UInt8
  targetKind : UInt8
  number : UInt64
  vetoNumber : UInt64

open Cancel in
/-- Op 1, [veto R, target W]. Only a winning veto names the exact passed proposal to cancel.
    The distributor independently decides whether the pending change can still be cancelled. -/
@[inline] def cancelHandler (_ : UInt64) : Handler 1 (Fin count) 1 VetoInput Unit where
  targets := fun _ => target
  specs := [(veto, proposalSpec false), (target, proposalSpec true)]
  distinct := [(veto, target)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← lamports veto) != 0) refused
    check ((← lamports target) != 0) refused
    check ((← GovProposal.q.passed veto) == PASSED) refused
    check ((← GovProposal.q.pad veto) == 0) refused
    check ((← GovProposal.q.actionKind veto) == VETO) refused
    check ((← GovProposal.q.passed target) == PASSED) refused
    check ((← GovProposal.q.pad target) == 0) refused
    let kind ← GovProposal.q.actionKind target
    check (kind < VETO) refused
    check (← same (GovProposal.q.realm veto) (GovProposal.q.realm target)) refused
    check (← same (GovProposal.q.targetKey veto) (.account target)) refused
    let number ← GovProposal.q.proposalId target
    check ((← GovProposal.q.newValue veto) == number) refused
    return ⟨kind, ← GovProposal.q.targetKind target, number, ← GovProposal.q.proposalId veto⟩
  compute := fun _ _ => pure ()
  fields := fun _ v _ _ => GovProposal.set [.word0 PROPOSAL VETOED v.kind v.targetKind 0]
  event := fun v _ _ => ⟨1, v.number, v.vetoNumber, 0, 0⟩

end Percolator.Futarchy
