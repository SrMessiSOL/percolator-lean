import Percolator.Conditional.Layout
import Percolator.RewardModule
import Percolator.Governance.Impl.OpenRealm
import Percolator.Governance.Impl.Propose

/-! Only Reward's rollover is spendable. A signed Core claim credits that
    counter. Ordinary Reward and conditional markets share a single PDA.
    Active pots, trader balances and outstanding claims are never counted. -/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBranch LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

open Percolator.Reward.Handlers

/-- Original governance record as read by Incentives. -/
@[inline] def proposalSpec {ι : Type} (write : Bool) : AccountSpec ι where
  writable := write
  owner := .program
  minSize := Percolator.Incentives.GovProposal.size
  exactSize := some Percolator.Incentives.GovProposal.size
  tag := some (0, Percolator.Incentives.PROPOSAL)
  errTag := Err.invalidAccountData

namespace Funding

open Start in
@[inline] def collectHandler (sig : PdaSigner (Fin 10)) (now : UInt64) :
    Handler 1 (Fin 10) 1 StartRead StartPlan where
  targets := fun _ => config
  specs := (startEpoch sig now).specs
  distinct := (startEpoch sig now).distinct
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    startRead
  compute := fun v _ => do
    Scalar.require (v.claim > 0) Err.invalidArgument
    let available ← Scalar.add v.rollover v.claim
    return ⟨0, available, 0, 0, 0⟩
  fields := fun _ _ _ t => .put Percolator.Reward.Rec.Reward.rolloverOff t.rest .nil
  after := fun a slot b p => claimCall.toAfterSigned sig a slot b p
  event := fun a _ b => ⟨5, a.claim, b.rest, 0, 0⟩

accounts Configure := terms, payer, realm, config, inc, distributor, system

structure View where
  dao : Pubkey
  reward : Pubkey
  incentive : Pubkey
  distributorKey : Pubkey
  period : UInt64
  epoch : UInt64
  delay : UInt64
  interval : UInt64
  low : UInt64
  step : UInt64
  lot : UInt64
  depth : UInt64
  feeRate : UInt64
  pot : UInt64
  veto : UInt64
  exception : UInt64

open Configure in
@[inline] def createTerms : CreateCall (Fin count) View UInt64 where
  address := { tag := 0x4d525442, seed1 := .account realm, account := terms }
  payer := payer
  system := system
  size := Terms.size
  contents := fun v _ n _ => Terms.init
    { realm := v.dao, reward := v.reward, incentives := v.incentive, incProgram := v.distributorKey
      period := v.period, interval := v.interval, batches := n, low := v.low, step := v.step
      lot := v.lot, depth := v.depth, feeRate := v.feeRate, proposalPot := v.pot, vetoPot := v.veto
      exception := v.exception, epoch := v.epoch, delay := v.delay }

open Configure Percolator.GovernanceModule Percolator.Incentives in
@[inline] def configureHandler (_ : UInt64) : Handler 0 (Fin count) 73 View UInt64 where
  targets := nofun
  specs := [(terms, {writable := true}), (payer, {signer := true, writable := true}),
    (realm, { realmSpec with signer := true }),
    (config, Percolator.Reward.Rec.Reward.account {signer := true}),
    (inc, {owner := .account distributor, minSize := IncentiveConfig.size, exactSize := some IncentiveConfig.size, tag := some (0, IncentiveConfig.marker)})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 73) Err.invalidInstructionData
    check (← same (.field inc IncentiveConfig.govProgramOff) .program) Err.invalidAccountData
    check (← same (.field inc IncentiveConfig.govRealmOff) (.account realm)) Err.invalidAccountData
    check (← same (.field inc IncentiveConfig.mintOff) (.field realm GovRealm.mintOff)) Err.invalidAccountData
    check (← same (.field config Percolator.Reward.Rec.Reward.targetMintOff)
      (.field realm GovRealm.mintOff)) Err.invalidAccountData
    check (!(← same (.field config Percolator.Reward.Rec.Reward.quoteMintOff)
      (.field realm GovRealm.mintOff))) Err.invalidAccountData
    return ⟨← readKey realm, ← readKey config, ← readKey inc, ← readKey distributor,
      ← word realm GovRealm.votingPeriodSlotsOff, ← IncentiveConfig.q.epochLenSlots inc,
      ← IncentiveConfig.q.activationDelayEpochs inc, ← arg 1, ← arg 9, ← arg 17, ← arg 25,
      ← arg 33, ← arg 41, ← arg 49, ← arg 57, ← arg 65⟩
  compute := fun v _ => do
    Scalar.require (v.interval > 0 && v.low > 0 && v.step > 0 && v.lot > 0) Err.invalidArgument
    Scalar.require (v.depth > 0 && v.feeRate > 0 && v.exception <= 1) Err.invalidArgument
    Scalar.require (v.epoch > 0 && v.delay > 0) Err.invalidArgument
    let span ← Scalar.mulDiv v.step 7 1
    let _ ← Scalar.add v.low span
    let margin ← Scalar.add v.period v.epoch
    let available ← Scalar.mulDiv (v.delay - 1) v.epoch 1
    Scalar.require (margin <= available) Err.invalidArgument
    let n := v.period / v.interval
    Scalar.require (n > 0 && n * v.interval == v.period) Err.invalidArgument
    Scalar.require (v.pot > 0 && v.veto > 0) Err.invalidArgument
    let total ← Scalar.add v.pot v.veto
    let _ ← Scalar.mulDiv total n 1
    return n
  fields := nofun
  event := fun v _ n => ⟨8, n, v.pot, v.veto, v.exception⟩

end Funding

def collect (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Start.count
    (fun i => Handler.entryPda (startAuthority.storedBump Start.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Funding.collectHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def configure (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Funding.Configure.count (fun i =>
    unroll_entry (Handler.createEntry Funding.createTerms Funding.configureHandler Err.invalidArgument i))
    Err.invalidArgument input

open Percolator.GovernanceModule in
def openRealm (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenRealm.count
    (fun i => Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased (input := i))
    Err.invalidArgument input)

open Percolator.GovernanceModule in
def propose (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry proposeHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

end Percolator.Conditional
