import Percolator.Futarchy.Impl.GenesisMarkets
import Percolator.Futarchy.Impl.GenesisFunding
import Percolator.Records

/-! Core pays accrued fees directly to the elected quote vault. No account
    supplied by a caller can set the amount or receive the payment. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis.Fees
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Rec (Market)

accounts Collect := book, plan, row, pool, insurance, insProgram, dex, market, auth,
  dest, quote, vault, token, core
open Collect

@[inline] def authority : PdaCheck (Fin count) where
  tag := 0x65656667 -- gfee
  seed1 := .account book
  account := auth

structure Reserves where
  status : UInt8
  insured : UInt64
  buffered : UInt64
  insuranceFloor : UInt64
  bufferFloor : UInt64
  accrued : UInt64
  balance : UInt64
  target : UInt64

/-- Core interprets a zero ask as "take everything". Only a positive,
    fully covered amount can reach the CPI. -/
@[inline] def payment (a : Reserves) (_ : UInt64) : Scalar UInt64 := do
  Scalar.require (a.status == Percolator.STATUS_ACTIVE) refused
  Scalar.require (a.insuranceFloor <= a.insured) refused
  Scalar.require (a.bufferFloor <= a.buffered) refused
  Scalar.require (0 < a.accrued) refused
  Scalar.require (a.balance < a.target) refused
  let gap := a.target - a.balance
  return if a.accrued < gap then a.accrued else gap

@[inline] def claim : BoundCpiSpecExt (Fin count) Reserves UInt64 :=
  .unsigned (.field insurance 24) core 544 16
    (fun _ _ amount => .u8 Percolator.IxOp.claimReward <| .u64 amount .nil)
    (fun _ _ _ => .cons dex false false <| .cons market true false <| .cons auth false true <|
      .cons dest true false <| .cons quote false false <| .cons vault true false <|
      .cons token false false .nil)

@[inline] def source : Query (Fin count) 1 Unit := do
  check (← same (Book.q.insProgram book) (.account insProgram)) refused
  check (← same (Book.q.insurance book) (.account insurance)) refused
  check ((← byte insurance 5) == 0) refused
  check (← same (.field insurance 24) (.account core)) refused
  check (← same (.field insurance 56) (.account dex)) refused
  check (← same (.field insurance 88) (.account market)) refused
  check (← same (.field insurance 120) (.account quote)) refused
  check ((← word insurance 160) == (← Market.q.marketId market)) refused
  check (← same (Market.q.dex market) (.account dex)) refused
  check (← same (Market.q.insuranceAuth market) (.account insurance)) refused
  check (← same (Market.q.bufferAuth market) (Book.q.buffer book)) refused
  check (← same (Market.q.rewardRecipient market) (.account auth)) refused

@[inline] def destination : Query (Fin count) 1 Unit := do
  elected book plan pool
  check (← same (Entry.q.plan row) (.account plan)) refused
  check (← same (Entry.q.recipient row) (Book.q.lpVault book)) refused
  check ((← Entry.q.lp row) == 1) refused
  check ((← Entry.q.claimed row) == 1) refused
  check (← same (Book.q.quote book) (.account quote)) refused
  check (← same (Plan.q.quoteVault plan) (.account dest)) refused
  Spot.checkMint quote
  Spot.custody dest quote (Book.q.lpAuthority book)

/-- Op 41 is permissionless. The elected DAO's pool must still be uninstalled.
    Core checks its DEX vault, token program, mint and signing authority. -/
@[inline] def collect (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Reserves UInt64 where
  targets := nofun
  specs := [(book, Book.account {}), (plan, Plan.account {}), (row, Entry.account {}),
    (pool, {owner := .program, tag := some (0, 0),
            minSize := Spot.Pool.size, exactSize := some Spot.Pool.size}),
    (insurance, Funding.poolSpec insProgram false),
    (market, {owner := .account core, tag := some (0, 0x50544b4d), writable := true,
              minSize := Market.size, exactSize := some Market.size}),
    (quote, Spot.mintSpec), (dest, Spot.tokens quote true), (vault, {writable := true})]
  distinct := [(dest, vault), (auth, dest), (auth, vault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    destination
    source
    return ⟨← Market.q.status market, ← Market.q.insurance market, ← Market.q.buffer market,
      ← Plan.q.insuranceFloor plan, ← Plan.q.bufferFloor plan, ← Market.q.rewardAccrued market,
      ← word dest 64, ← Plan.q.quoteTarget plan⟩
  compute := payment
  fields := nofun
  after := claim.toAfterSigned sig
  event := fun a _ amount => ⟨41, amount, a.accrued, a.balance, a.target⟩

end Percolator.Futarchy.Genesis.Fees
