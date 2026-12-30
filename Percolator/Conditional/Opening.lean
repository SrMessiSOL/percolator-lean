import Percolator.Conditional.Funding
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.DslPubkeyQuery

/-!
# Opening a conditional Reward decision

Reserve both budgets in the slot in which Governance created the
proposal. The rate used to compute both virtual quantities is read
once. Setting the proposal's reserved byte claims that proposal for
this session, including when it later fails or expires.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry
open Percolator.Incentives (GovProposal PROPOSAL)
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT ADD_TARGET)

namespace Opening
abbrev bad := Err.invalidAccountData

/-- For an original proposal, originalKey is the canonical applied mark
    or the account created by an addition. For a veto it is the original session's key. -/
@[inline] def initSession (termsKey rewardKey proposalKey originalKey : Pubkey)
    (number first endSlot deadline budget vetoHeld virtual vetoVirtual : UInt64) : Writes :=
  Session.init
    { terms := termsKey, reward := rewardKey, proposal := proposalKey, original := originalKey
      number := number, first := first, endSlot := endSlot, deadline := deadline
      budget := budget, vetoHeld := vetoHeld, virtual := virtual, vetoVirtual := vetoVirtual
      outcome := 0, created := 0, combined := 0, gap := 0
      passLo := 0, passHi := 0, failLo := 0, failHi := 0
      passSpent := 0, failSpent := 0, passBurn := 0, failBurn := 0, used := 0 }

structure View where
  termsKey : Pubkey
  rewardKey : Pubkey
  proposalKey : Pubkey
  watchKey : Pubkey
  kind : UInt8
  targetKind : UInt8
  number : UInt64
  endSlot : UInt64
  period : UInt64
  epoch : UInt64
  delay : UInt64
  batches : UInt64
  lot : UInt64
  proposalPot : UInt64
  vetoPot : UInt64
  rate : UInt64
  available : UInt64

structure Plan where
  deadline : UInt64
  budget : UInt64
  held : UInt64
  virtual : UInt64
  vetoVirtual : UInt64
  remaining : UInt64

/-- The exact difference is a remainder below 10^6. Low words agree
    exactly when the remainder vanishes, even if the products wrap. -/
@[noinline] def extraAtom (pot rate floor : UInt64) : UInt64 :=
  if pot * rate == floor * 1000000 then 0 else 1

/-- Round the virtual bid to a whole lot, always upwards. -/
@[inline] def virtualLots (pot rate lot : UInt64) : Scalar UInt64 := do
  Scalar.require (lot > 0) bad
  let floor ← Scalar.mulDiv pot rate 1000000
  let atoms ← Scalar.add floor (extraAtom pot rate floor)
  let lots := atoms / lot
  Scalar.add lots (if lots * lot == atoms then 0 else 1)

@[inline] def plan (v : View) (slot : UInt64) : Scalar Plan := do
  let stop ← Scalar.add slot v.period
  Scalar.require (stop == v.endSlot) bad
  let span ← Scalar.add v.delay 2
  let duration ← Scalar.mulDiv span v.epoch 1
  let deadline ← Scalar.add stop duration
  let budget ← Scalar.mulDiv v.proposalPot v.batches 1
  let held ← Scalar.mulDiv v.vetoPot v.batches 1
  let total ← Scalar.add budget held
  let remaining ← Scalar.sub v.available total
  let proposalLots ← virtualLots v.proposalPot v.rate v.lot
  let vetoLots ← virtualLots v.vetoPot v.rate v.lot
  return ⟨deadline, budget, held, proposalLots, vetoLots, remaining⟩

@[inline] def handler {n : Nat} (op : UInt64) (decision terms config proposal : Fin n)
    (watchFor : UInt8 → Query (Fin n) 1 Pubkey) (_ : UInt64) :
    Handler 3 (Fin n) 1 View Plan where
  targets := vec3 decision config proposal
  specs := [(decision, unused Session.size), (terms, Terms.account {}),
    (config, Percolator.Reward.Rec.Reward.account {writable := true}),
    (proposal, Percolator.Futarchy.proposalSpec true)]
  distinct := [(decision, config), (decision, proposal), (config, proposal)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← lamports proposal) != 0) bad
    check (← same (Terms.q.reward terms) (.account config)) bad
    check (← same (Terms.q.realm terms) (GovProposal.q.realm proposal)) bad
    check ((← GovProposal.q.passed proposal) == 0) bad
    check ((← GovProposal.q.pad proposal) == 0) bad
    let kind ← GovProposal.q.actionKind proposal
    let watchKey ← watchFor kind
    return ⟨← readKey terms, ← readKey config, ← readKey proposal, watchKey,
      kind, ← GovProposal.q.targetKind proposal, ← GovProposal.q.proposalId proposal,
      ← GovProposal.q.votingEndSlot proposal, ← Terms.q.period terms, ← Terms.q.epoch terms,
      ← Terms.q.delay terms, ← Terms.q.batches terms, ← Terms.q.lot terms,
      ← Terms.q.proposalPot terms, ← Terms.q.vetoPot terms,
      ← Percolator.Reward.Rec.Reward.q.rate config, ← Percolator.Reward.Rec.Reward.q.rollover config⟩
  compute := plan
  fields := vec3
    (fun v slot r => initSession v.termsKey v.rewardKey v.proposalKey v.watchKey
      v.number slot v.endSlot r.deadline r.budget r.held r.virtual r.vetoVirtual)
    (fun _ _ r => Writes.put Percolator.Reward.Rec.Reward.rolloverOff r.remaining .nil)
    (fun v _ _ => GovProposal.set [.word0 PROPOSAL 0 v.kind v.targetKind 2])
  event := fun v _ r => ⟨op, v.number, r.budget, r.held, r.deadline⟩

accounts Decision := decision, terms, config, proposal, watch, mark

/- Pin the address which distinguishes an applied and consumed weight
    from an unscheduled one, including proposal number zero. -/
open Decision in
@[inline] def appliedAddress : PdaCheck (Fin count) where
  tag := 0x61636e69
  seed1 := .key (.field terms Terms.incentivesOff)
  seed2 := .account proposal
  prog := .field terms Terms.incProgramOff
  account := mark

@[noinline] def acceptsKind (kind : UInt8) : Bool :=
  kind == SET_RATE || kind == SET_WEIGHT

@[noinline] def validWatch (kind : UInt8) (keyMatches cfgMatches isDistributor : Bool) : Bool :=
  if kind == SET_WEIGHT then keyMatches && cfgMatches else isDistributor

open Percolator.Incentives in
@[noinline] def validRecord (kind : UInt8) (bytes : UInt64) (magic : UInt32) : Bool :=
  if kind == SET_WEIGHT then bytes == IncentiveTarget.size && magic == IncentiveTarget.marker
  else bytes == IncentiveConfig.size && magic == IncentiveConfig.marker

open Decision Percolator.Incentives in
@[inline] def decisionHandler (now : UInt64) : Handler 3 (Fin count) 1 View Plan :=
  let base := handler 9 decision terms config proposal (fun kind => do
    check (acceptsKind kind) bad
    check (← same (.owner watch) (Terms.q.incProgram terms)) bad
    let bytes ← Query.size watch
    check (bytes >= 40) bad
    check (validRecord kind bytes (← tag watch 0)) bad
    let keyMatches ← same (.account watch) (GovProposal.q.targetKey proposal)
    let cfgMatches ← same (IncentiveTarget.q.cfg watch) (Terms.q.incentives terms)
    let isDistributor ← same (.account watch) (Terms.q.incentives terms)
    check (validWatch kind keyMatches cfgMatches isDistributor) bad
    readKey mark) now
  { base with after := fun _ _ _ p => do
      let _ ← appliedAddress.run p
      pure () }

accounts Addition := decision, terms, config, proposal, incKey, rewardedKey, watch, distributor

open Addition in
@[inline] def address : PdaCheck (Fin count) where
  tag := 0x74636e69
  seed1 := .account incKey
  seed2 := .account rewardedKey
  prog := .account distributor
  account := watch

open Addition in
/-- The external address is checked in the same atomic instruction.
    No signer for the distributor is created. -/
@[inline] def additionHandler (now : UInt64) : Handler 3 (Fin count) 1 View Plan :=
  let base := handler 24 decision terms config proposal (fun kind => do
    check (kind == ADD_TARGET) bad
    check ((← Query.size watch) == 0) bad
    requireKeyEqConst (.owner watch) systemProgId bad
    check (← same (Terms.q.incentives terms) (.account incKey)) bad
    check (← same (Terms.q.incProgram terms) (.account distributor)) bad
    check (← same (GovProposal.q.targetKey proposal) (.account rewardedKey)) bad
    readKey watch) now
  { base with after := fun _ _ _ p => do
      let _ ← address.run p
      pure () }

end Opening

def openDecision (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Opening.Decision.count
    (fun i => Handler.entry Opening.decisionHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def openAddition (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Opening.Addition.count
    (fun i => Handler.entry Opening.additionHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

end Percolator.Conditional
