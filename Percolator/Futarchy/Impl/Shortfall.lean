import Percolator.Futarchy.Impl.SeedPool

/-! A single permissionless transition for an unachievable LP. Core keeps any
    accrued fees until the next Reward start. Only matched quote changes
    accounting buckets here. The recorded COIN burns from the bound escrow. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Seed.Shortfall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers
open Percolator.Futarchy.Spot (Pool)

-- Keep the original Start positions for marketRead and its signer.
-- The otherwise unused epoch, quoteMint and dexVault slots carry the
-- target escrow, target mint and pending pool. This call has no Core CPI.
open Start
abbrev escrow := Start.epoch
abbrev mint := Start.quoteMint
abbrev pool := Start.dexVault
abbrev voidMarker : UInt64 := 0x44494F56 -- VOID

structure State where
  head : UInt64
  goal : UInt64
  matched : UInt64
  coins : UInt64
  carry : UInt64
  finalFees : UInt64
  terminal : Bool
  pending : UInt64
  balance : UInt64

@[inline] def plan (a : State) (_ : UInt64) : Scalar UInt64 := do
  let available ← Scalar.add a.carry a.finalFees
  Scalar.require (unreachableGoal a.terminal a.goal a.matched available) PErr.invalidStatus
  let released ← Scalar.add a.carry a.matched
  let unreserved ← Scalar.sub a.balance a.pending
  Scalar.require (released <= unreserved) PErr.insufficientFunds
  return released

@[inline] def destroy : BoundCpiSpecExt (Fin 10) State UInt64 :=
  .unsigned (.account token) token 256 16
    (fun a _ _ => .u8 8 (.u64 a.coins .nil))
    (fun _ _ _ => .cons escrow true false <| .cons mint true false <| .cons authority false true .nil)

/-- Op 29. No signer can select the destination, change the goal or cancel
    a live round. The pool and the header both record the terminal state. -/
@[inline] def handler (sig : PdaSigner (Fin 10)) (_ : UInt64) :
    Handler 2 (Fin 10) 1 State UInt64 where
  targets := DslBranch.vec2 config pool
  specs := [(config, {writable := true, owner := .program, tag := some (0, Rec.Reward.marker),
                      minSize := configSize, exactSize := some configSize}),
    (pool, {writable := true, owner := .program, tag := some (0, fundingMarker),
            minSize := Pool.size, exactSize := some Pool.size}),
    (escrow, {writable := true, owner := .account token, minSize := 165, exactSize := some 165}),
    (mint, {writable := true, owner := .account token, minSize := 82, exactSize := some 82}),
    (quoteVault, {owner := .account token, minSize := 165, exactSize := some 165})]
  distinct := [(config, pool), (escrow, quoteVault)]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← word config Rec.Reward.activeQuoteOff) == 0) RErr.epochActive
    check ((← byte config abandonedOff) == 0) PErr.invalidStatus
    check (Activate.classicToken (← readKey token)) Err.incorrectProgramId
    check (← same (.field config poolOff) (.account pool)) PErr.invalidParams
    check (← same (.field config Rec.Reward.percProgOff) (.account core)) RErr.progMismatch
    check (← same (.field config Rec.Reward.dexOff) (.account dex)) RErr.dexMismatch
    check (← same (.field config Rec.Reward.marketOff) (.account market)) RErr.mktMismatch
    check (← same (.field config Rec.Reward.targetEscrowOff) (.account escrow)) RErr.vaultMismatch
    check (← same (.field config Rec.Reward.targetMintOff) (.account mint)) RErr.mintMismatch
    check (← same (.field config Rec.Reward.quoteVaultOff) (.account quoteVault)) RErr.vaultMismatch
    check (← same (.field escrow 32) (.account authority)) RErr.recipientBad
    check (← same (.field quoteVault 32) (.account authority)) RErr.recipientBad
    let m ← marketRead
    return ⟨← word config 0, ← word config goalOff, ← word config matchedOff, ← word config coinOff,
      ← word config Rec.Reward.rolloverOff, m.accrued, ← noMoreFees m.over,
      ← word config Rec.Reward.pendingClaimsOff, ← word quoteVault 64⟩
  compute := plan
  fields := fun i a _ released =>
    DslBranch.vec2
      (Writes.put 0 (a.head ||| 0x1000000000000) <| .put matchedOff 0 <| .put coinOff 0 <|
        .put Rec.Reward.rolloverOff released .nil)
      (Writes.put 0 voidMarker .nil) i
  after := fun a slot released p => do
    if a.coins != 0 then destroy.toAfterSigned sig a slot released p
  event := fun a _ released => ⟨29, a.coins, a.matched, released, a.finalFees⟩

end Percolator.Futarchy.Seed.Shortfall
