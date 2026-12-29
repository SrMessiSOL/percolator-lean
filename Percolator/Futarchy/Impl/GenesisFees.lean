import Percolator.Futarchy.Impl.GenesisBook
import Percolator.Records
import Percolator.Reward.Records

/-! Bind Genesis to the existing Core → Reward auction. Only the native
    Reward authority receives trading fees. Genesis never signs a claim. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt
open Percolator.Rec (Market)
open Percolator.Reward.Rec (Reward)

accounts Begin := book, dao, mint, vault, authority, quote, insurance, buffer, insProgram,
  pool, lpVault, lpAuthority, distributor, mintAuthority, incProgram,
  rewardConfig, rewardProgram, market, rewardAuthority, core

namespace Begin
@[inline] def rewardPda : PdaCheck (Fin count) where
  tag := 0x6d776572 -- rewm
  seed1 := .account rewardConfig
  account := rewardAuthority
  prog := .account rewardProgram

@[inline] def rewardSpec : AccountSpec (Fin count) where
  owner := .account rewardProgram
  tag := some (0, Reward.marker)
  minSize := Reward.size
  exactSize := some Reward.size

@[inline] def marketSpec : AccountSpec (Fin count) where
  owner := .account core
  tag := some (0, Market.marker)
  minSize := Market.size
  exactSize := some Market.size

/-- The signed realm chooses the deployment at opening. Bind both the
    market address and its generation. Reused addresses alone are insufficient. -/
@[inline] def feeSource : Query (Fin count) 33 Unit := do
  check (← same (.field insurance 24) (.account core)) refused
  check (← same (.field insurance 56) (Market.q.dex market)) refused
  check (← same (.field insurance 88) (.account market)) refused
  check ((← word insurance 160) == (← Market.q.marketId market)) refused
  check (← same (Market.q.insuranceAuth market) (.account insurance)) refused
  check (← same (Market.q.bufferAuth market) (.account buffer)) refused
  check (← same (Market.q.rewardRecipient market) (.account rewardAuthority)) refused

@[inline] def auction : Query (Fin count) 33 Unit := do
  check (← same (Reward.q.percProg rewardConfig) (.account core)) refused
  check (← same (Reward.q.dex rewardConfig) (Market.q.dex market)) refused
  check (← same (Reward.q.market rewardConfig) (.account market)) refused
  check ((← Reward.q.marketId rewardConfig) == (← Market.q.marketId market)) refused
  check (← same (Reward.q.quoteMint rewardConfig) (.account quote)) refused
  check (← same (Reward.q.targetMint rewardConfig) (.account mint)) refused

end Begin
end Percolator.Futarchy.Genesis
