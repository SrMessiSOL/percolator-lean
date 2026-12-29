import Percolator.Futarchy.Impl.GenesisFees

/-! The Core recipient, its auction and the assets must agree at opening.
    The native Reward program owns the subsequent auction lifecycle. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Genesis.Begin
open Percolator.Rec (Market)
open Percolator.Reward.Rec (Reward)

def GenesisFeeSource : Prop := ∀ (a : Query.Inputs (Fin count)),
  let m := Market.readBytes (a.acct market).data
  let i := (a.acct insurance).data
  feeSource.eval a = .ok () →
    byteArrayReadPubkey i 24 = a.key core ∧ byteArrayReadPubkey i 56 = m.dex ∧
    byteArrayReadPubkey i 88 = a.key market ∧ byteArrayReadU64 i 160 = m.marketId ∧
    m.insuranceAuth = a.key insurance ∧ m.bufferAuth = a.key buffer ∧
    m.rewardRecipient = a.key rewardAuthority

def GenesisFeeDestination : Prop := ∀ (a : Query.Inputs (Fin count)),
  let m := Market.readBytes (a.acct market).data
  let r := Reward.readBytes (a.acct rewardConfig).data
  auction.eval a = .ok () →
    r.percProg = a.key core ∧ r.dex = m.dex ∧ r.market = a.key market ∧
    r.marketId = m.marketId ∧ r.quoteMint = a.key quote ∧ r.targetMint = a.key mint

/-- The authority is derived under Reward itself, from the bound config. -/
def GenesisFeeAuthority : Prop :=
  rewardPda = { tag := 0x6d776572, seed1 := .account rewardConfig,
                account := rewardAuthority, prog := .account rewardProgram } ∧
  rewardSpec = { owner := .account rewardProgram, tag := some (0, 0x4d574552),
                 minSize := 336, exactSize := some 336 } ∧
  marketSpec = { owner := .account core, tag := some (0, 0x50544b4d),
                 minSize := 456, exactSize := some 456 }

end Percolator.Futarchy.Audit
