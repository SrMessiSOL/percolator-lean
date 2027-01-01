import Percolator.Conditional.Impl.Layout
import LeanSVM.Verify.DslArith
import Percolator.Governance.Impl.OpenRealm
import Percolator.Governance.Impl.Propose

/-! Opening terms bind the realm to a Reward account and an Incentives distributor.
    Reward's own Collect instruction sends the accrued fees to the quote vault. -/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBranch LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

/-- Original governance record as read by Incentives. -/
@[inline] def proposalSpec {ι : Type} (write : Bool) : AccountSpec ι where
  writable := write
  owner := .program
  minSize := Percolator.Incentives.GovProposal.size
  exactSize := some Percolator.Incentives.GovProposal.size
  tag := some (0, Percolator.Incentives.PROPOSAL)
  errTag := Err.invalidAccountData

namespace Funding

accounts Configure := terms, payer, realm, config, inc, distributor, system

structure View where
  (dao reward incentive distributorKey : Pubkey)
  (period epoch delay interval : UInt64)
  (low step lot depth : UInt64)
  (feeRate pot veto exception : UInt64)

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
    (inc, {owner := .account distributor, minSize := IncentiveConfig.size,
           exactSize := some IncentiveConfig.size, tag := some (0, IncentiveConfig.marker)})]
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
    let available ← Scalar.mulDiv v.delay v.epoch 1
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

end Percolator.Conditional
