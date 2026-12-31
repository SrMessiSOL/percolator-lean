import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Reward.Records
import Percolator.Conditional.Impl.Layout

/-!
# Conditional auction collateral

A single position at the canonical address for a decision and trader
backs the orders of both outcomes. The quote obligation follows the
position, leaving ordinary Reward auctions the same free quote.

After resolution, post all orders before withdrawing either asset. A void
decision authorizes full refunds without posting any of its orders.
Each withdrawal empties one balance and signs only for the bound vault.
The SPL transfer and the balance update are atomic.
-/
set_option autoImplicit false

namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch

namespace Custody

abbrev badAccount := Err.invalidAccountData

accounts Open := position, payer, decision, user, system

structure Opening where
  (sessionKey userKey : Pubkey)
  deadline : UInt64

open Open in
@[inline] def createPosition : CreateCall (Fin count) Opening Unit where
  address := { tag := 0x534F5042, seed1 := .account decision, seed2 := .account user, account := position }
  payer := payer
  system := system
  size := Position.size
  contents := fun v _ _ _ => Position.init
    { decision := v.sessionKey, user := v.userKey, cash := 0, stock := 0
      yesCash := 0, noCash := 0, yesCoin := 0, noCoin := 0, fees := 0, pending := 0
      yesBatch := 0, noBatch := 0, yesSide := 0, noSide := 0 }

open Open in
@[inline] def openHandler (_ : UInt64) : Handler 0 (Fin count) 1 Opening Unit where
  targets := nofun
  specs := [(position, { writable := true }), (payer, { writable := true, signer := true }),
    (decision, Session.account {}), (user, { signer := true })]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Session.q.outcome decision) == 0) badAccount
    return ⟨← readKey decision, ← readKey user, ← Session.q.endSlot decision⟩
  compute := fun v slot => Scalar.require (slot < v.deadline) badAccount
  fields := nofun
  event := fun _ slot _ => ⟨10, slot, 0, 0, 0⟩

accounts Move := position, decision, config, user, wallet, vault, mint, authority, token

namespace Move

structure View where
  (balance requested : UInt64)
  (outcome pending deadline : UInt64)
  (decimals bump : UInt8)
  coin : Bool
  claims : UInt64

structure Plan where
  (amount balance claims : UInt64)

@[inline] def rewardAuthority : PdaCheck (Fin count) where
  tag := Percolator.Reward.TAG_REW_AUTH
  seed1 := .account config
  account := authority

@[inline] def deposit : SplTransferCall (Fin count) View Plan where
  tokProg := token
  src := wallet
  mint := mint
  dst := vault
  auth := .signer user
  amount := fun _ p => p.amount
  decimals := fun v => v.decimals
  programs := .classic

@[inline] def withdraw : SplTransferCall (Fin count) View Plan where
  tokProg := token
  src := vault
  mint := mint
  dst := wallet
  auth := .pda authority Percolator.Reward.TAG_REW_AUTH config (fun v => v.bump)
  amount := fun _ p => p.amount
  decimals := fun v => v.decimals
  programs := .classic

@[inline] def transferPlan (payOut : Bool) (v : View) (slot : UInt64) : Scalar Plan := do
  if payOut then
    Scalar.require (v.outcome == 3 || ((v.outcome == 1 || v.outcome == 2) && v.pending == 0)) badAccount
    Scalar.require (0 < v.balance) Err.invalidArgument
    let claims ← Scalar.sub v.claims (if v.coin then 0 else v.balance)
    return ⟨v.balance, 0, claims⟩
  else
    Scalar.require (v.outcome == 0 && slot < v.deadline) badAccount
    Scalar.require (0 < v.requested) Err.invalidArgument
    let total ← Scalar.add v.balance v.requested
    let claims ← Scalar.add v.claims (if v.coin then 0 else v.requested)
    return ⟨v.requested, total, claims⟩

/-- The opcode fixes the asset, the allowed direction and the balance word.
    The instruction never supplies an outgoing amount or an arbitrary recipient. -/
@[inline] def handler {l : UInt64} (op : UInt64) (coin payOut : Bool)
    (mintOff vaultOff balanceOff : UInt64) (quantity : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (_ : UInt64) : Handler 2 (Fin count) l View Plan where
  targets := vec2 position config
  specs := [(position, Position.account { writable := true }), (decision, Session.account {}),
    (config, Percolator.Reward.Rec.Reward.account { writable := true }), (user, { signer := true }),
    (wallet, { writable := true, owner := .account token, minSize := 165, exactSize := some 165 }),
    (vault, { writable := true, owner := .account token, minSize := 165, exactSize := some 165 }),
    (mint, { owner := .account token, minSize := 82, exactSize := some 82 })]
  distinct := [(position, config), (wallet, vault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == l) Err.invalidInstructionData
    requireKeyEqConst (.account token) splTokenProgId Err.incorrectProgramId
    check (← same (Position.q.decision position) (.account decision)) badAccount
    check (← same (Position.q.user position) (.account user)) badAccount
    check (← same (Session.q.reward decision) (.account config)) badAccount
    check (← same (.field config mintOff) (.account mint)) badAccount
    check (← same (.field config vaultOff) (.account vault)) badAccount
    check (← same (.field wallet 0) (.account mint)) badAccount
    check (← same (.field wallet 32) (.account user)) badAccount
    check (← same (.field vault 0) (.account mint)) badAccount
    check (← same (.field vault 32) (.account authority)) badAccount
    return ⟨← word position balanceOff, ← quantity, ← Session.q.outcome decision,
      ← Position.q.pending position, ← Session.q.endSlot decision, ← byte mint 44, sig.bump,
      coin, ← word config Percolator.Reward.Rec.Reward.pendingClaimsOff⟩
  compute := transferPlan payOut
  fields := fun i _ _ t => vec2 (Writes.put balanceOff t.balance .nil)
    (Writes.put Percolator.Reward.Rec.Reward.pendingClaimsOff t.claims .nil) i
  after := fun v _ t p => if payOut then withdraw.run v t p else deposit.run v t p
  event := fun _ slot t => ⟨op, t.amount, t.balance, slot, 0⟩

open Percolator.Reward.Rec (Reward)
@[inline] def putQuote := handler (l := 9) 11 false false Reward.quoteMintOff Reward.quoteVaultOff
  Position.cashOff (arg 1)
@[inline] def putCoin := handler (l := 9) 12 true false Reward.targetMintOff Reward.targetEscrowOff
  Position.stockOff (arg 1)
@[inline] def takeQuote := handler (l := 1) 13 false true Reward.quoteMintOff Reward.quoteVaultOff
  Position.cashOff (Query.pure 0)
@[inline] def takeCoin := handler (l := 1) 14 true true Reward.targetMintOff Reward.targetEscrowOff
  Position.stockOff (Query.pure 0)

end Move
end Custody

end Percolator.Conditional
