import Percolator.Conditional.Funding
import Percolator.Conditional.Batches
import LeanSVM.Verify.DslPdaStoredBump

/-! Resolve only complete paired books. Users post receipts after the
    single aggregate burn. VOID bypasses every debit, fee and burn. -/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBranch LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)
namespace Close
abbrev bad := Err.invalidAccountData

structure Evidence where
  yes : Wide
  no : Wide

@[inline] def pair {n : Nat} (a : Fin n) : Query (Fin n) 1 Evidence := do
  return ⟨⟨← Session.q.passLo a, ← Session.q.passHi a⟩,
          ⟨← Session.q.failLo a, ← Session.q.failHi a⟩⟩

structure View where
  prices : Evidence
  kind : UInt8
  targetKind : UInt8
  stop : UInt64
  limit : UInt64
  batches : UInt64
  created : UInt64
  combined : UInt64
  gap : UInt64
  budget : UInt64
  veto : UInt64
  available : UInt64
  yesCost : UInt64
  noCost : UInt64
  yesBurn : UInt64
  noBurn : UInt64

structure Result where
  outcome : UInt64
  spend : UInt64
  burn : UInt64
  remaining : UInt64
  held : UInt64

@[inline] def readMarket {n : Nat} (decision terms config proposal escrow mint token : Fin n) :
    Query (Fin n) 1 View := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check (← same (Session.q.terms decision) (.account terms)) bad
  check (← same (Session.q.proposal decision) (.account proposal)) bad
  check (← same (Session.q.reward decision) (.account config)) bad
  check (← same (Terms.q.realm terms) (GovProposal.q.realm proposal)) bad
  check ((← Session.q.outcome decision) == 0) bad
  check ((← Session.q.number decision) == (← GovProposal.q.proposalId proposal)) bad
  check ((← Session.q.endSlot decision) == (← GovProposal.q.votingEndSlot proposal)) bad
  check ((← GovProposal.q.passed proposal) == 0 && (← GovProposal.q.pad proposal) == 2) bad
  check (← same (.field config Percolator.Reward.Rec.Reward.targetEscrowOff) (.account escrow)) bad
  check (← same (.field config Percolator.Reward.Rec.Reward.targetMintOff) (.account mint)) bad
  requireKeyEqConst (.account token) splTokenProgId bad
  return ⟨← pair decision, ← GovProposal.q.actionKind proposal, ← GovProposal.q.targetKind proposal,
    ← Session.q.endSlot decision, ← Session.q.deadline decision, ← Terms.q.batches terms,
    ← Session.q.created decision, ← Session.q.combined decision, ← Session.q.gap decision,
    ← Session.q.budget decision, ← Session.q.vetoHeld decision, ← word config 304,
    ← Session.q.passSpent decision, ← Session.q.failSpent decision,
    ← Session.q.passBurn decision, ← Session.q.failBurn decision⟩

/-- A missing pair can never be opened after the voting deadline.
    For already opened books the caller must finish clearing or wait
    until expiry. Omitting the last crank cannot force an early refund. -/
@[inline] def settle (v : View) (slot deadline : UInt64) (won veto : Bool) :
    Scalar Result := do
  Scalar.require (slot >= v.stop || (veto && deadline == 0)) bad
  let late := slot >= deadline
  let missing := v.created < v.batches || v.gap != 0
  Scalar.require (late || missing || v.combined == v.batches) bad
  let voided := late || missing
  let outcome := Depth.pick voided 3 (Depth.pick won 1 2)
  let cost := Depth.pick voided 0 (Depth.pick won v.yesCost v.noCost)
  let burn := Depth.pick voided 0 (Depth.pick won v.yesBurn v.noBurn)
  let unspent ← Scalar.sub v.budget cost
  let held := if veto then Depth.pick late 0 unspent else Depth.pick (outcome == 1) v.veto 0
  let both ← Scalar.add unspent v.veto
  let free ← Scalar.sub both held
  let remaining ← Scalar.add v.available free
  return ⟨outcome, cost, burn, remaining, held⟩

@[inline] def writeResult (r : Result) : Writes :=
  Session.set [.outcome r.outcome, .vetoHeld r.held]

@[inline] def publish (v : View) (r : Result) : Writes :=
  GovProposal.set [.word0 PROPOSAL (if r.outcome == 1 then PASSED else 0)
    v.kind v.targetKind (if r.outcome == 1 then 0 else 1)]

@[inline] def burnSpec {n : Nat} {V R : Type} (escrow mint authority token : Fin n)
    (amount : R → UInt64) : BoundCpiSpecExt (Fin n) V R :=
  .unsigned (.const splTokenProgId) token 256 16
    (fun _ _ b => IxBytes.u8 8 (IxBytes.u64 (amount b) IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons escrow true false <| BoundEntries.cons mint true false <|
      BoundEntries.cons authority false true BoundEntries.nil)

accounts Finish := decision, terms, config, proposal, escrow, mint, authority, token

open Finish in
@[inline] def auth : PdaCheck (Fin count) where
  tag := Percolator.Reward.TAG_REW_AUTH
  seed1 := .account config
  account := authority

open Finish in
@[inline] def handler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 3 (Fin count) 1 View Result where
  targets := vec3 decision config proposal
  specs := [(decision, Session.account {writable := true}), (terms, Terms.account {}),
    (config, Percolator.Reward.Rec.Reward.account {writable := true}),
    (proposal, Percolator.Conditional.proposalSpec true),
    (escrow, {writable := true, owner := .account token, minSize := 165}),
    (mint, {writable := true, owner := .account token, minSize := 82})]
  distinct := [(decision, config), (decision, proposal), (config, proposal)]
  errAlias := Err.invalidArgument
  read := do
    let v ← readMarket decision terms config proposal escrow mint token
    check (v.kind < 3) bad
    return v
  compute := fun v slot => settle v slot v.limit (gt v.prices.yes v.prices.no) false
  fields := vec3
    (fun _ _ r => writeResult r)
    (fun _ _ r => Writes.put 304 r.remaining .nil)
    (fun v _ r => publish v r)
  after := fun v slot r p => do
    if r.burn != 0 then
      (burnSpec (V := View) escrow mint authority token Result.burn).toAfterSigned sig v slot r p
  event := fun _ _ r => ⟨19, r.outcome, r.spend, r.burn, r.held⟩

end Close

def finishDecision (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Close.Finish.count
    (fun i => Handler.entryPda (Close.auth.storedBump Close.Finish.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Close.handler Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Conditional
