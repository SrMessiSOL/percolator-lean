import Percolator.Reward.Impl.StartEpoch
import Percolator.Reward.Impl.SettleEpoch
import Percolator.Reward.Impl.SubmitBid
import Percolator.Reward.Impl.ClaimQuote

/-! Fee-funded protocol liquidity. The new program preserves the entire REWM
    prefix and the upstream bid, epoch and claim formats. No instruction
    accepts an old 336-byte configuration or chooses a payout destination. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Seed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers

abbrev configSize : UInt64 := 392
abbrev goalOff : UInt64 := 336
abbrev matchedOff : UInt64 := 344
abbrev coinOff : UInt64 := 352
abbrev poolOff : UInt64 := 360

/-- Widen only the config specification, retaining upstream checks on all other accounts. -/
@[inline] def widen {n : Nat} (cfg : Fin n)
    (specs : List (Fin n × AccountSpec (Fin n))) : List (Fin n × AccountSpec (Fin n)) :=
  specs.map fun (i, s) =>
    (i, if i == cfg then { s with minSize := configSize, exactSize := some configSize } else s)

@[inline] def setupHandler (sig : PdaSigner (Fin 10)) (slot : UInt64) :
    Handler 1 (Fin 10) 33 SetupRead Unit :=
  { initReward sig slot with
    specs := widen Setup.config (initReward sig slot).specs
    fields := fun _ a _ _ => .put goalOff 0 <| .put matchedOff 0 <| .put coinOff 0 <|
      .put poolOff 0 <| .put 368 0 <| .put 376 0 <| .put 384 0 <| setupWrites sig.bump a }

@[inline] def bidHandler (_ : UInt64) : Handler 2 (Fin 7) 9 BidRead BidPlan :=
  { submitBid with specs := widen Bid.config submitBid.specs, read := bidRead }

@[inline] def payoutHandler (slot : UInt64) : Handler 2 (Fin 9) 1 ClaimRead ClaimPlan :=
  { claimAndClose slot with specs := widen Claim.config (claimAndClose slot).specs }

/-- Byte 6 is reserved in the original Reward header. The flag keeps the
    immutable threshold and binding available for audit after a shortfall. -/
abbrev abandonedOff : UInt64 := 6

@[noinline] def effectiveGoal (goal : UInt64) (abandoned : UInt8) : UInt64 :=
  if abandoned == 0 then goal else 0

@[noinline] def remainingPnl (id mine pnl : UInt64) (sameDex : Bool) : UInt64 :=
  if id == mine then (if sameDex then pnl else 0) else 0

open Start in
/-- Resolution can still release quote at the final positive PnL claim.
    Reward already verifies the original account key, owner, id and DEX.
    When that market is gone, a replacement cannot contribute more fees. -/
@[inline] def noMoreFees (over : Bool) : Query (Fin 10) 1 Bool := do
  let owned ← same (.owner market) (.account core)
  let full := (← size market) == Percolator.Rec.Market.size
  let pending ← branch (owned && full)
    (do
      let id ← word market Percolator.Rec.Market.marketIdOff
      let mine ← word config Rec.Reward.marketIdOff
      let sameDex ← same (.field market Percolator.Rec.Market.dexOff) (.account dex)
      let pnl ← word market Percolator.Rec.Market.totalPosPnlOff
      return remainingPnl id mine pnl sameDex)
    (return 0)
  return over && pending == 0

/-- Only use the capacity bound between auctions. No addition of the
    reserve and half-pot can wrap. Equality keeps the entire last round. -/
@[noinline] def fundingGap (goal matched : UInt64) : UInt64 :=
  if matched < goal then goal - matched else 0

@[inline] def unreachableGoal (done : Bool) (goal matched available : UInt64) : Bool :=
  done && (available >>> 1) < fundingGap goal matched

structure Round where
  auction : StartRead
  finalQuote : Bool
  goal : UInt64
  matched : UInt64

/-- Keep each scalar choice separate from the checked arithmetic for strict replay. -/
@[noinline] def phaseAmount (matched goal funding burning : UInt64) : UInt64 :=
  if matched < goal then funding else burning

/-- Open against the original batch threshold, then cap bidding before
    computing virtual bids. The withheld half is never part of the bid pot.
    Past the goal Reward sees its entire budget, including all carry. -/
@[inline] def roundPlan (r : Round) (slot : UInt64) : Scalar StartPlan := do
  let a := r.auction
  let available ← Scalar.add a.rollover a.claim
  Scalar.require (!unreachableGoal r.finalQuote r.goal r.matched available) PErr.invalidStatus
  Scalar.require (available >= a.minBatch || a.over) RErr.belowMinBatch
  let budget := phaseAmount r.matched r.goal (available >>> 1) available
  let minimum := phaseAmount r.matched r.goal 0 a.minBatch
  let opened ← startPlan { a with claim := budget, rollover := 0, minBatch := minimum } slot
  let rest ← Scalar.sub available opened.pot
  return { opened with rest := rest }

open Start in
@[inline] def roundHandler (sig : PdaSigner (Fin 10)) (now : UInt64) :
    Handler 2 (Fin 10) 1 Round StartPlan where
  targets := (startEpoch sig now).targets
  specs := widen config (startEpoch sig now).specs
  distinct := (startEpoch sig now).distinct
  errAlias := PErr.aliasedAccounts
  read := do
    let goal ← word config goalOff
    check (goal > 0) PErr.invalidParams
    let a ← startRead
    let mode ← byte config abandonedOff
    return ⟨a, ← noMoreFees a.over, effectiveGoal goal mode, ← word config matchedOff⟩
  compute := roundPlan
  fields := fun i a slot b => (startEpoch sig now).fields i a.auction slot b
  after := fun a slot b p => (startEpoch sig now).after a.auction slot b p
  event := fun a slot b => (startEpoch sig now).event a.auction slot b

structure Closing where
  auction : SettleRead
  goal : UInt64
  matched : UInt64
  coins : UInt64

structure Award where
  outcome : SettlePlan
  matched : UInt64
  coins : UInt64

/-- The full bidder liability remains reserved, including any rounding dust.
    Only the matching quote comes out of rollover. No bid is counted twice. -/
@[inline] def awardPlan (a : Closing) (slot : UInt64) : Scalar Award := do
  let b ← settlePlan a.auction slot
  let portion := phaseAmount a.matched a.goal b.paid 0
  let remaining ← Scalar.sub b.rollover portion
  let quote ← Scalar.add a.matched portion
  let base ← Scalar.add a.coins (phaseAmount a.matched a.goal a.auction.total 0)
  return ⟨{ b with rollover := remaining }, quote, base⟩

open Settle in
@[inline] def awardHandler (sig : PdaSigner (Fin 6)) (now : UInt64) :
    Handler 2 (Fin 6) 1 Closing Award where
  targets := (settleEpoch sig now).targets
  specs := widen config (settleEpoch sig now).specs
  distinct := (settleEpoch sig now).distinct
  errAlias := PErr.aliasedAccounts
  read := do
    let goal := effectiveGoal (← word config goalOff) (← byte config abandonedOff)
    return ⟨← settleRead, goal, ← word config matchedOff, ← word config coinOff⟩
  compute := awardPlan
  fields := fun i _ _ b =>
    if i = 0 then .put matchedOff b.matched <| .put coinOff b.coins <| settleConfigWrites b.outcome
    else settleEpochWrites b.outcome
  after := fun a slot b p => do
    if a.matched >= a.goal then
      (settleEpoch sig now).after a.auction slot b.outcome p
  event := fun a slot b => (settleEpoch sig now).event a.auction slot b.outcome

end Percolator.Futarchy.Seed
