import Percolator.Conditional.Opening
import Percolator.Conditional.Settlement
import Percolator.Conditional.Clock

/-! A veto draws only on the original hold. Its result and cancellation of
    an already scheduled action commit together, including any token burn. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBranch LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)
open Percolator.GovernanceModule (VETO SET_RATE SET_WEIGHT)
namespace Challenge
abbrev bad := Err.invalidAccountData

accounts Start := decision, terms, original, target, proposal, inc, watch, mark

structure Grant where
  termsKey : Pubkey
  configKey : Pubkey
  proposalKey : Pubkey
  parent : Pubkey
  targetKind : UInt8
  number : UInt64
  stop : UInt64
  period : UInt64
  limit : UInt64
  held : UInt64
  virtual : UInt64

@[inline] def checkLink {n : Nat} (terms original target proposal : Fin n) :
    Query (Fin n) 1 Unit := do
  check ((← lamports proposal) != 0 && (← lamports target) != 0) bad
  check ((← GovProposal.q.actionKind proposal) == VETO) bad
  check (← same (GovProposal.q.realm proposal) (Terms.q.realm terms)) bad
  check (← same (GovProposal.q.targetKey proposal) (.account target)) bad
  check ((← GovProposal.q.newValue proposal) == (← Session.q.number original)) bad
  check ((← GovProposal.q.pad target) == 0) bad

open Start in
@[inline] def start (_ : UInt64) : Handler 3 (Fin count) 1 Grant Unit where
  targets := vec3 decision original proposal
  specs := [(decision, unused Session.size), (terms, Terms.account {}),
    (original, Session.account {writable := true}), (target, Percolator.Futarchy.proposalSpec false),
    (proposal, Percolator.Futarchy.proposalSpec true)]
  distinct := [(decision, original), (decision, proposal), (original, proposal), (target, proposal)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    checkLink terms original target proposal
    let clock ← VetoClock.timing terms original target inc watch mark
    check ((← Session.q.used original) == 0) bad
    check ((← GovProposal.q.pad proposal) == 0 && (← GovProposal.q.passed proposal) == 0) bad
    return ⟨← readKey terms, ← pubkeyField original Session.rewardOff, ← readKey proposal,
      ← readKey original, ← GovProposal.q.targetKind proposal, ← GovProposal.q.proposalId proposal,
      ← GovProposal.q.votingEndSlot proposal, ← Terms.q.period terms, clock.slotLimit,
      ← Session.q.vetoHeld original, ← Session.q.vetoVirtual original⟩
  compute := fun v slot => do
    let stop ← Scalar.add slot v.period
    Scalar.require (v.held > 0 && stop == v.stop && stop < v.limit) bad
  fields := fun i v slot _ => vec3
    (Opening.initSession v.termsKey v.configKey v.proposalKey v.parent v.number slot v.stop
      v.limit v.held 0 v.virtual 0)
    (Session.set [.vetoHeld 0, .used 1])
    (GovProposal.set [.word0 PROPOSAL 0 VETO v.targetKind 2]) i
  event := fun v _ _ => ⟨21, v.number, v.held, v.virtual, v.limit⟩

structure State where
  market : Close.View
  approval : Close.Evidence
  clock : VetoClock.Timing
  action : UInt8
  targetKind : UInt8
  low : UInt64
  step : UInt64
  slots : UInt64
  exception : UInt64

@[noinline] def equalWide (a b : Wide) : Bool := a.lo == b.lo && a.hi == b.hi

@[noinline] def verdict (strong : Bool) (experiment : UInt64) (first second : Bool) : Bool :=
  strong || (experiment == 1 && first && second)

@[noinline] def status (outcome : UInt64) : UInt8 :=
  if outcome == 1 then VETOED else PASSED

@[noinline] def deliver (outcome : UInt64) (scheduled : Bool) : Bool :=
  outcome == 1 && scheduled

/-- Both worlds have the same total duration. Touching a boundary in
    one batch or a rounded display price is insufficient for the exception. -/
@[inline] def wins (s : State) : Bool :=
  let p := s.approval
  let v := s.market.prices
  let top := scaled (s.low + s.step * 7) s.slots
  let bottom := scaled s.low s.slots
  verdict (stronger p.yes p.no v.yes v.no) s.exception
    (equalWide p.yes top && equalWide p.no bottom)
    (equalWide v.yes top && equalWide v.no bottom)

accounts Finish := decision, terms, config, proposal, escrow, mint, authority, token,
  original, target, inc, watch, distributor, payer, mark

open Finish in
@[inline] def auth : PdaCheck (Fin count) where
  tag := Percolator.Reward.TAG_REW_AUTH
  seed1 := .account config
  account := authority

open Finish in
@[inline] def revoke (op : UInt8) : BoundCpiSpecExt (Fin count) State Close.Result :=
  .unsigned (.key (.field terms Terms.incProgramOff)) distributor 352 8
    (fun _ _ _ => .u8 op .nil)
    (fun _ _ _ => .cons inc true false <| .cons target false false <|
      if op == 8 then .nil else .cons watch true false <|
        if op == 11 then .cons payer true false .nil else .nil)

open Finish in
@[inline] def finish (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 4 (Fin count) 1 State Close.Result where
  targets := vec4 decision config proposal target
  specs := [(decision, Session.account {writable := true}), (terms, Terms.account {}),
    (config, Percolator.Reward.Rec.Reward.account {writable := true}),
    (proposal, Percolator.Futarchy.proposalSpec true), (original, Session.account {}),
    (target, Percolator.Futarchy.proposalSpec true), (inc, {writable := true}),
    (escrow, {writable := true, owner := .account token, minSize := 165}),
    (mint, {writable := true, owner := .account token, minSize := 82})]
  distinct := [(decision, config), (decision, proposal), (decision, target), (config, proposal),
    (config, target), (proposal, target), (decision, original)]
  errAlias := Err.invalidArgument
  read := do
    checkLink terms original target proposal
    check (← same (Session.q.original decision) (.account original)) bad
    check ((← Session.q.used original) == 1) bad
    check (← same (Terms.q.incProgram terms) (.account distributor)) bad
    -- Read the fixed layouts together before branching on the presence
    -- of the optional application mark and target.
    let v ← Close.readMarket decision terms config proposal escrow mint token
    let approval ← Close.pair original
    let kind ← GovProposal.q.actionKind target
    let recipient ← GovProposal.q.targetKind target
    let low ← Terms.q.low terms
    let step ← Terms.q.step terms
    let period ← Terms.q.period terms
    let mode ← Terms.q.exception terms
    let clock ← VetoClock.timing terms original target inc watch mark
    return ⟨v, approval, clock, kind, recipient, low, step, period, mode⟩
  compute := fun v slot => Close.settle v.market slot v.clock.slotLimit (wins v) true
  fields := fun i v _ r => vec4
    (Session.set [.outcome r.outcome, .vetoHeld r.held, .deadline v.clock.slotLimit])
    (Writes.put 304 r.remaining .nil)
    (Close.publish v.market r)
    (GovProposal.set [.word0 PROPOSAL (status r.outcome)
      v.action v.targetKind 0]) i
  after := fun v slot r p => do
    if r.burn != 0 then
      (Close.burnSpec (V := State) escrow mint authority token Close.Result.burn).toAfterSigned sig v slot r p
    if deliver r.outcome v.clock.scheduled then
      if v.action == SET_RATE then (revoke 8).toAfter v slot r p
      else if v.action == SET_WEIGHT then (revoke 10).toAfter v slot r p
      else (revoke 11).toAfter v slot r p
  event := fun _ _ r => ⟨22, r.outcome, r.spend, r.burn, r.held⟩

accounts Unused := decision, terms, config, target, inc, watch, mark
accounts Remainder := decision, terms, config, original, target, inc, watch, mark

structure Hold where
  held : UInt64
  free : UInt64
  limit : UInt64

/-- After cancellation the pending fields in Incentives have been erased.
    Only then use the limit observed and recorded at successful delivery.
    In every other case a later scheduling can move the release date. -/
@[inline] def release {n : Nat} (child : Bool) (decision terms config original target inc watch mark : Fin n)
    (_ : UInt64) : Handler 2 (Fin n) 1 Hold UInt64 where
  targets := vec2 decision config
  specs := [(decision, Session.account {writable := true}), (terms, Terms.account {}),
    (config, Percolator.Reward.Rec.Reward.account {writable := true}),
    (original, Session.account {}), (target, Percolator.Futarchy.proposalSpec false)]
  distinct := [(decision, config)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Session.q.terms decision) (.account terms)) bad
    check (← same (Session.q.reward decision) (.account config)) bad
    check (← same (Session.q.proposal original) (.account target)) bad
    let outcome ← Session.q.outcome decision
    check (outcome != 0) bad
    let linked ← same (Session.q.original decision) (.account original)
    check (if child then linked else true) bad
    let limit ← Query.branch (child && outcome == 1)
      (do
        check ((← GovProposal.q.passed target) == VETOED) bad
        Session.q.deadline decision)
      (do
        let clock ← VetoClock.timing terms original target inc watch mark
        return clock.slotLimit)
    return ⟨← Session.q.vetoHeld decision, ← word config 304, limit⟩
  compute := fun v slot => do
    Scalar.require (slot >= v.limit && v.held > 0) bad
    Scalar.add v.free v.held
  fields := fun i _ _ free => vec2 (Session.set [.vetoHeld 0]) (Writes.put 304 free .nil) i
  event := fun v _ free => ⟨if child then 25 else 23, v.held, v.limit, free, 0⟩

open Unused in
@[inline] def unusedHold := release false decision terms config decision target inc watch mark
open Remainder in
@[inline] def childHold := release true decision terms config original target inc watch mark

end Challenge

def openVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Start.count
    (fun i => Handler.entry Challenge.start getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def finishVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Finish.count
    (fun i => Handler.entryPda
      (Challenge.auth.storedBump Challenge.Finish.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Challenge.finish Err.invalidArgument (input := i)) Err.invalidArgument input)

def releaseVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Unused.count
    (fun i => Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def releaseRemainder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Remainder.count
    (fun i => Handler.entry Challenge.childHold getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

end Percolator.Conditional
