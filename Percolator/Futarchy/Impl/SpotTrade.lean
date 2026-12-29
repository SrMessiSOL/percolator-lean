import Percolator.Futarchy.Impl.SpotPool
import Percolator.Futarchy.Impl.SpotMath

/-! One signed payment in, one PDA payment out. The clock, writes and
    both transfers share one instruction and commit together. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Spot
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt

-- Accounts follow the direction of payment. Sell spends base, buy spends quote.
accounts Swap := pool, trader, source, mintIn, vaultIn, vaultOut, mintOut, dest, authority, tokenProgram

structure Order where
  gross : UInt64
  minimum : UInt64
  rate : UInt64
  x : UInt64
  y : UInt64
  accrued : UInt64
  inDecimals : UInt8
  outDecimals : UInt8
  bump : UInt8

structure Trade where
  net : UInt64
  out : UInt64
  fees : UInt64

@[inline] def price (v : Order) : Scalar Trade := do
  let net ← netIn v.gross v.rate
  let out ← amountOut v.x v.y net
  Scalar.require (out > 0 && out >= v.minimum) Err.invalidArgument
  let fees ← Scalar.add v.accrued (v.gross - net)
  return ⟨net, out, fees⟩

namespace Swap

@[inline] def receiveInput : SplTransferCall (Fin count) Order Trade where
  tokProg := tokenProgram
  src := source
  mint := mintIn
  dst := vaultIn
  auth := .signer trader
  amount := fun v _ => v.gross
  decimals := fun v => v.inDecimals
  programs := .classic

@[inline] def payOutput : SplTransferCall (Fin count) Order Trade where
  tokProg := tokenProgram
  src := vaultOut
  mint := mintOut
  dst := dest
  auth := .pda authority vaultTag pool (fun v => v.bump)
  amount := fun _ t => t.out
  decimals := fun v => v.outDecimals
  programs := .classic

@[inline] def handler (buy : Bool) (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 17 Order Trade where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (trader, {signer := true}),
    (mintIn, mintSpec), (mintOut, mintSpec),
    (source, tokens mintIn true), (vaultIn, tokens mintIn true),
    (vaultOut, tokens mintOut true), (dest, tokens mintOut true)]
  distinct := [(source, vaultIn), (vaultOut, dest), (vaultIn, vaultOut), (source, dest)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 17) Err.invalidInstructionData
    idle pool
    let a := if buy then mintOut else mintIn
    let b := if buy then mintIn else mintOut
    check (← same (Pool.q.baseMint pool) (.account a)) bad
    check (← same (Pool.q.quoteMint pool) (.account b)) bad
    check (← same (Pool.q.baseVault pool) (.account (if buy then vaultOut else vaultIn))) bad
    check (← same (Pool.q.quoteVault pool) (.account (if buy then vaultIn else vaultOut))) bad
    let base ← Pool.q.base pool
    let quote ← Pool.q.quote pool
    check (base > 0 && quote > 0) bad
    let accrued ← if buy then Pool.q.quoteFees pool else Pool.q.baseFees pool
    return ⟨← arg 1, ← arg 9, ← Pool.q.bps pool,
      if buy then quote else base, if buy then base else quote, accrued,
      ← byte mintIn 44, ← byte mintOut 44, sig.bump⟩
  compute := fun v _ => price v
  fields := fun _ v _ t =>
    if buy then Pool.set [.base (v.y - t.out), .quote (v.x + t.net), .quoteFees t.fees]
    else Pool.set [.base (v.x + t.net), .quote (v.y - t.out), .baseFees t.fees]
  event := fun v _ t => ⟨if buy then 2 else 1, v.gross, t.net, t.out, t.fees⟩
  after := fun v _ t p => do
    receiveInput.run v t p
    payOutput.run v t p

end Swap

accounts Sweep := pool, vault, mint, treasury, authority, tokenProgram

namespace Sweep

structure Claim where
  amount : UInt64
  decimals : UInt8
  bump : UInt8

@[inline] def payTreasury : SplTransferCall (Fin count) Claim Unit where
  tokProg := tokenProgram
  src := vault
  mint := mint
  dst := treasury
  auth := .pda authority vaultTag pool (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

/-- Anyone can trigger collection. Both the destination and its current
    SPL authority must match the DAO's initialization. -/
@[inline] def handler (isQuote : Bool) (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 1 Claim Unit where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (mint, mintSpec),
    (vault, tokens mint true), (treasury, tokens mint true)]
  distinct := [(vault, treasury)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    idle pool
    check (← same (if isQuote then Pool.q.quoteMint pool else Pool.q.baseMint pool) (.account mint)) bad
    check (← same (if isQuote then Pool.q.quoteVault pool else Pool.q.baseVault pool) (.account vault)) bad
    check (← same (if isQuote then Pool.q.quoteTreasury pool else Pool.q.baseTreasury pool) (.account treasury)) bad
    custody treasury mint (Pool.q.dao pool)
    let due ← if isQuote then Pool.q.quoteFees pool else Pool.q.baseFees pool
    check (due > 0) Err.invalidArgument
    return ⟨due, ← byte mint 44, sig.bump⟩
  compute := fun _ _ => pure ()
  fields := fun _ _ _ _ => if isQuote then Pool.set [.quoteFees 0] else Pool.set [.baseFees 0]
  event := fun v _ _ => ⟨if isQuote then 4 else 3, v.amount, 0, 0, 0⟩
  after := fun v _ u p => payTreasury.run v u p

end Sweep
end Percolator.Futarchy.Spot
