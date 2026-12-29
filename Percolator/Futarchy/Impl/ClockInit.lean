import LeanSVM.Verify.CreateHandlerForm
import Percolator.Futarchy.Impl.LP
import Percolator.Futarchy.Impl.SlotMath

/-! The DAO commits the observation parameters once. Each existing pending
    proposal can get one decision PDA. No party supplies observations. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Timed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open Percolator.Futarchy.Spot (Pool idle)
open Percolator.Incentives (GovProposal)

accounts Configure := pool, dao

structure Settings where
  interval : UInt64
  delay : UInt64
  initial : Wide
  cap : Wide

@[inline] def nonzero (x : Wide) : Bool := choose (x.lo == 0) x.hi x.lo != 0

open Configure in
@[inline] def configureHandler (_ : UInt64) : Handler 1 (Fin count) 49 Settings Unit where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (dao, {signer := true})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 49) Err.invalidInstructionData
    idle pool
    check (← same (Pool.q.dao pool) (.account dao)) refused
    check ((← Pool.q.interval pool) == 0) refused
    let step ← arg 1
    check (step > 0) Err.invalidArgument
    let cap : Wide := ⟨← arg 33, ← arg 41⟩
    check (nonzero cap) Err.invalidArgument
    return ⟨step, ← arg 9, ⟨← arg 17, ← arg 25⟩, cap⟩
  compute := fun _ _ => pure ()
  fields := fun _ v _ _ => Pool.set [.interval v.interval, .delaySlots v.delay,
    .initialLo v.initial.lo, .initialHi v.initial.hi, .capLo v.cap.lo, .capHi v.cap.hi]
  event := fun v _ _ => ⟨16, v.interval, v.delay, 0, 0⟩

accounts Issue := decision, payer, proposal, pool, system

structure Mandate where
  key : Pubkey
  realm : Pubkey
  liquidity : Pubkey
  number : UInt64
  deadline : UInt64

open Issue in
@[inline] def createDecision : CreateCall (Fin count) Mandate Unit where
  address := { tag := 0x43454446, seed1 := .account proposal, account := decision }
  payer := payer
  system := system
  size := Decision.size
  contents := fun v _ _ _ => Decision.init
    { outcome := 0, liquidityGap := 0, reserved := 0, proposal := v.key, realm := v.realm
      proposalId := v.number, endSlot := v.deadline, passLow := 0, failLow := 0
      coveredThrough := 0, passHigh := 0, failHigh := 0, pool := v.liquidity, lockedCoin := 0 }

open Issue in
@[inline] def issueHandler (_ : UInt64) : Handler 0 (Fin count) 1 Mandate Unit where
  targets := nofun
  specs := [(decision, {writable := true}), (payer, {writable := true, signer := true}),
    (proposal, proposalSpec false), (pool, Pool.account {})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Pool.q.interval pool) > 0) refused
    check ((← GovProposal.q.passed proposal) == 0) refused
    check ((← GovProposal.q.pad proposal) == 0) refused
    check ((← GovProposal.q.actionKind proposal) <= Percolator.GovernanceModule.VETO) refused
    check (← same (GovProposal.q.realm proposal) (Pool.q.dao pool)) refused
    return ⟨← readKey proposal, ← pubkeyField proposal GovProposal.realmOff, ← readKey pool,
      ← GovProposal.q.proposalId proposal, ← GovProposal.q.votingEndSlot proposal⟩
  compute := fun v slot => Scalar.require (slot < v.deadline) refused
  fields := nofun
  event := fun v _ _ => ⟨17, v.number, v.deadline, 0, 0⟩

structure Starting where
  opening : LP.Opening
  delay : UInt64
  interval : UInt64
  initial : Wide

/-- Start the clock and reserve both assets in the same write. -/
@[inline] def startWith {n : Nat}
    (pool decision proposal baseClaims quoteClaims baseVault quoteVault
      passCoin failCoin passCash failCash : Fin n) (now : UInt64) :
    Handler 1 (Fin n) 1 Starting (LP.Leg × LP.Leg) :=
  let lp := LP.launchWith pool decision proposal baseClaims quoteClaims baseVault quoteVault
    passCoin failCoin passCash failCash now
  { targets := lp.targets
    specs := lp.specs
    distinct := lp.distinct
    errAlias := lp.errAlias
    read := do
      let a ← lp.read
      check (← same (Decision.q.pool decision) (.account pool)) refused
      check ((← Decision.q.coveredThrough decision) == 0) refused
      let step ← Pool.q.interval pool
      check (step > 0) refused
      return ⟨a, ← Pool.q.delaySlots pool, step, ⟨← Pool.q.initialLo pool, ← Pool.q.initialHi pool⟩⟩
    compute := fun v slot => do
      let pair ← lp.compute v.opening slot
      let length := v.opening.deadline - slot
      Scalar.require (v.delay < length) refused
      Scalar.require (v.interval < length) refused
      return pair
    fields := fun _ v slot pair => Pool.set [
      .startSlot (slot + v.delay), .lastSlot slot,
      .pObsLo v.initial.lo, .pObsHi v.initial.hi, .pSumLo 0, .pSumHi 0,
      .fObsLo v.initial.lo, .fObsHi v.initial.hi, .fSumLo 0, .fSumHi 0,
      .sObsLo v.initial.lo, .sObsHi v.initial.hi, .sSumLo 0, .sSumHi 0]
      (lp.fields 0 v.opening slot pair)
    event := fun v slot t => ⟨11, slot, v.opening.deadline, t.2.base, t.2.quote⟩ }

open LP.Launch in
@[inline] def startHandler (now : UInt64) : Handler 1 (Fin count) 1 Starting (LP.Leg × LP.Leg) :=
  startWith pool decision proposal baseClaims quoteClaims baseVault quoteVault
    passCoin failCoin passCash failCash now

end Percolator.Futarchy.Timed
