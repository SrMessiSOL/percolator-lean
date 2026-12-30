import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Reward.Records
import Percolator.Conditional.Layout

/-!
# Conditional auction collateral

A single position at the canonical address for a decision and trader
backs the orders of both outcomes. Deposits increase only this position.
They never increase the free quote available to ordinary Reward auctions.

After resolution, post all orders before withdrawing either asset. A void
decision authorizes full refunds without posting any of its orders.
Each withdrawal empties one balance and signs only for the bound vault.
The SPL transfer and the balance update are atomic.
-/
set_option autoImplicit false

namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite

namespace Custody

abbrev badAccount := Err.invalidAccountData

accounts Open := position, payer, decision, user, system

structure Opening where
  sessionKey : Pubkey
  userKey : Pubkey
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
  balance : UInt64
  requested : UInt64
  outcome : UInt64
  pending : UInt64
  deadline : UInt64
  decimals : UInt8
  bump : UInt8

structure Plan where
  amount : UInt64
  balance : UInt64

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
    return ⟨v.balance, 0⟩
  else
    Scalar.require (v.outcome == 0 && slot < v.deadline) badAccount
    Scalar.require (0 < v.requested) Err.invalidArgument
    let total ← Scalar.add v.balance v.requested
    return ⟨v.requested, total⟩

/-- The opcode fixes the asset, the allowed direction and the balance word.
    The instruction never supplies an outgoing amount or an arbitrary recipient. -/
@[inline] def handler {l : UInt64} (op : UInt64) (payOut : Bool)
    (mintOff vaultOff balanceOff : UInt64) (quantity : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (_ : UInt64) : Handler 1 (Fin count) l View Plan where
  targets := fun _ => position
  specs := [(position, Position.account { writable := true }), (decision, Session.account {}),
    (config, Percolator.Reward.Rec.Reward.account {}), (user, { signer := true }),
    (wallet, { writable := true, owner := .account token, minSize := 165, exactSize := some 165 }),
    (vault, { writable := true, owner := .account token, minSize := 165, exactSize := some 165 }),
    (mint, { owner := .account token, minSize := 82, exactSize := some 82 })]
  distinct := [(wallet, vault)]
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
      ← Position.q.pending position, ← Session.q.endSlot decision, ← byte mint 44, sig.bump⟩
  compute := transferPlan payOut
  fields := fun _ _ _ t => Writes.put balanceOff t.balance .nil
  after := fun v _ t p => if payOut then withdraw.run v t p else deposit.run v t p
  event := fun _ slot t => ⟨op, t.amount, t.balance, slot, 0⟩

@[inline] def putQuote := handler (l := 9) 11 false Percolator.Reward.Rec.Reward.quoteMintOff Percolator.Reward.Rec.Reward.quoteVaultOff Position.cashOff (arg 1)
@[inline] def putCoin := handler (l := 9) 12 false Percolator.Reward.Rec.Reward.targetMintOff Percolator.Reward.Rec.Reward.targetEscrowOff Position.stockOff (arg 1)
@[inline] def takeQuote := handler (l := 1) 13 true Percolator.Reward.Rec.Reward.quoteMintOff Percolator.Reward.Rec.Reward.quoteVaultOff Position.cashOff (Query.pure 0)
@[inline] def takeCoin := handler (l := 1) 14 true Percolator.Reward.Rec.Reward.targetMintOff Percolator.Reward.Rec.Reward.targetEscrowOff Position.stockOff (Query.pure 0)

end Move
end Custody

def openPosition (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Custody.Open.count (fun i =>
    unroll_entry (Handler.createEntry Custody.createPosition Custody.openHandler Err.invalidArgument i))
    Err.invalidArgument input

open Custody.Move

def depositQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      putQuote Err.invalidArgument (input := i)) Err.invalidArgument input)

def depositCoin (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      putCoin Err.invalidArgument (input := i)) Err.invalidArgument input)

def withdrawQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      takeQuote Err.invalidArgument (input := i)) Err.invalidArgument input)

def withdrawCoin (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      takeCoin Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Conditional
