import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Futarchy.Impl.CoupledMath
import Percolator.Futarchy.Impl.ClaimTrade
import Percolator.Futarchy.Impl.SpotPool

/-! Signed transfers for three-market swaps. Classic SPL transfers do not
    withhold any fees, so the payment's full input joins the selected balance.
    Only the DAO's registered wallets may sign a split or merge through its PDA. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Live
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry
open Percolator.Futarchy.Spot (Pool tokens mintSpec)
open Percolator.Futarchy.Claims (Vault)

-- The two asset groups follow the direction of payment, including for buys.
accounts Swap := pool, decision, trader, source, dest, authority, tokenProgram, thisProgram,
  inRecord, inVault, inMint, inEscrow, inPassMint, inPass, inFailMint, inFail, inAuthority,
  outRecord, outVault, outMint, outEscrow, outPassMint, outPass, outFailMint, outFail, outAuthority

namespace Swap

structure Payment where
  market : UInt8
  buy : Bool
  gross : UInt64
  minimum : UInt64
  deadline : UInt64
  mergeable : UInt64
  available : UInt64
  inDecimals : UInt8
  outDecimals : UInt8
  bump : UInt8

abbrev specs : List (Fin count × AccountSpec (Fin count)) :=
  [(pool, Pool.account {writable := true}), (decision, Decision.account {}),
   (trader, {signer := true}), (source, tokens inMint true), (dest, tokens outMint true),
   (inRecord, Vault.account {writable := true}), (outRecord, Vault.account {writable := true}),
   (inMint, mintSpec), (outMint, mintSpec),
   (inVault, tokens inMint true), (outVault, tokens outMint true),
   (inEscrow, tokens inMint true), (outEscrow, tokens outMint true),
   (inPassMint, {mintSpec with writable := true}), (inFailMint, {mintSpec with writable := true}),
   (outPassMint, {mintSpec with writable := true}), (outFailMint, {mintSpec with writable := true}),
   (inPass, tokens inMint true), (inFail, tokens inMint true),
   (outPass, tokens outMint true), (outFail, tokens outMint true)]

abbrev distinct : List (Fin count × Fin count) :=
  [(trader, authority), (source, dest), (source, inVault), (source, inPass), (source, inFail),
   (dest, outVault), (dest, outPass), (dest, outFail), (inRecord, outRecord), (inMint, outMint)]

/-- Both legs must use the original spot and conditional accounts, even
    when there are enough claims to pay without calling the vault. -/
@[inline] def leg (quote : Bool) (record vault mint yes no : Fin count) : Query (Fin count) 19 Unit := do
  check (← same (if quote then Pool.q.quoteClaims pool else Pool.q.baseClaims pool) (.account record)) refused
  check (← same (if quote then Pool.q.quoteVault pool else Pool.q.baseVault pool) (.account vault)) refused
  check (← same (if quote then Pool.q.quoteMint pool else Pool.q.baseMint pool) (.account mint)) refused
  check (← same (if quote then Pool.q.passCash pool else Pool.q.passCoin pool) (.account yes)) refused
  check (← same (if quote then Pool.q.failCash pool else Pool.q.failCoin pool) (.account no)) refused

@[inline] def route (buy : Bool) : Query (Fin count) 19 Unit := do
  leg buy inRecord inVault inMint inPass inFail
  leg (!buy) outRecord outVault outMint outPass outFail

@[inline] def claims (record escrow yes no : Fin count) : Query (Fin count) 19 Unit := do
  check (← same (Vault.q.decision record) (.account decision)) refused
  check (← same (Vault.q.collateralVault record) (.account escrow)) refused
  check (← same (Vault.q.passMint record) (.account yes)) refused
  check (← same (Vault.q.failMint record) (.account no)) refused

/-- Matching conditional inputs are merged after receiving payment.
    Spot payments never change either pair of SPL claim balances. -/
@[inline] def pairs (market : UInt8) (gross yes no : UInt64) : Scalar UInt64 := do
  let y ← Scalar.add yes (selectWord (market == 1) gross 0)
  let n ← Scalar.add no (selectWord (market == 2) gross 0)
  return selectWord (market == 0) 0 (selectWord (y <= n) y n)

@[inline] def read (sig : PdaSigner (Fin count)) : Query (Fin count) 19 Payment := do
  check ((← ixLen) == 19) Err.invalidInstructionData
  let market ← argByteAt 1
  let direction ← argByteAt 2
  check (market <= 2) Err.invalidInstructionData
  check (direction <= 1) Err.invalidInstructionData
  check (((← word pool 0) >>> 40) == 1) refused
  check (← same (Pool.q.decision pool) (.account decision)) refused
  check ((← Decision.q.outcome decision) == 0) refused
  check (← same (.account thisProgram) .program) Err.incorrectProgramId
  check (← same (.field source 32) (.account trader)) refused
  let buy := direction == 1
  Query.branch buy (route true) (route false)
  claims inRecord inEscrow inPassMint inFailMint
  claims outRecord outEscrow outPassMint outFailMint
  let gross ← arg 3
  let m ← (pairs market gross (← word inPass 64) (← word inFail 64)).query
  let present := selectWord (market == 1) (← word outPass 64) (← word outFail 64)
  return ⟨market, buy, gross, ← arg 11, ← Decision.q.endSlot decision, m, present,
    ← byte inMint 44, ← byte outMint 44, sig.bump⟩

/-- Select the already checked roles before calling SPL. Each direction
    has exactly one transfer site, including its program check. -/
@[noinline] def venue (market : UInt8) (spot yes no : AccountView) : AccountView :=
  if market == 0 then spot else if market == 1 then yes else no

@[inline] def receiveInput (p : Query.Cursor (Fin count)) (market : UInt8) :
    SplTransferCall AccountView Payment UInt64 where
  tokProg := p.slot tokenProgram
  src := p.slot source
  mint := venue market (p.slot inMint) (p.slot inPassMint) (p.slot inFailMint)
  dst := venue market (p.slot inVault) (p.slot inPass) (p.slot inFail)
  auth := .signer (p.slot trader)
  amount := fun v _ => v.gross
  decimals := fun v => v.inDecimals
  programs := .classic

@[inline] def payOutput (p : Query.Cursor (Fin count)) (market : UInt8) :
    SplTransferCall AccountView Payment UInt64 where
  tokProg := p.slot tokenProgram
  src := venue market (p.slot outVault) (p.slot outPass) (p.slot outFail)
  mint := venue market (p.slot outMint) (p.slot outPassMint) (p.slot outFailMint)
  dst := p.slot dest
  auth := .pda (p.slot authority) Spot.vaultTag (p.slot pool) (fun v => v.bump)
  amount := fun _ out => out
  decimals := fun v => v.outDecimals
  programs := .classic

-- Keep the same two self-calls on every execution path. A zero amount
-- reaches a read-only receipt, never a zero-sized token transfer.
@[noinline] def claimOp (split : Bool) (amount : UInt64) : UInt8 :=
  if amount == 0 then 22 else if split then 3 else 4

@[inline] def emptyHandler (_ : UInt64) : Handler 0 (Fin Claims.Move.count) 9 Unit Unit where
  targets := nofun
  specs := [(Claims.Move.user, {signer := true})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    check ((← arg 1) == 0) Err.invalidArgument
  compute := fun _ _ => pure ()
  fields := nofun
  event := fun _ _ _ => ⟨22, 0, 0, 0, 0⟩

/-- Fixed self-CPI into the existing claim handler, using the LP PDA as user.
    The 12 inner accounts are in exactly the order of Claims.Move. -/
@[inline] def claim (split : Bool) : BoundCpiSpecExt (Fin count) Unit UInt64 :=
  .unsigned .program thisProgram 904 16
    (fun _ _ amount => .u8 (claimOp split amount) (.u64 amount .nil))
    (fun _ _ _ =>
      .cons (if split then outRecord else inRecord) true false <|
      .cons decision false false <| .cons authority false true <|
      .cons (if split then outVault else inVault) true false <|
      .cons (if split then outMint else inMint) false false <|
      .cons (if split then outEscrow else inEscrow) true false <|
      .cons (if split then outPassMint else inPassMint) true false <|
      .cons (if split then outPass else inPass) true false <|
      .cons (if split then outFailMint else inFailMint) true false <|
      .cons (if split then outFail else inFail) true false <|
      .cons (if split then outAuthority else inAuthority) false false <|
      .cons tokenProgram false false .nil)

@[noinline] def shortfall (market : UInt8) (out available : UInt64) : UInt64 :=
  if market != 0 && available < out then out - available else 0

/-- Credit input, merge matching claims, split only the output shortfall,
    then transfer the complete quoted output including any arbitrage gain. -/
@[inline] def pay (sig : PdaSigner (Fin count)) (v : Payment) (slot out : UInt64)
    (p : Query.Cursor (Fin count)) : SolanaM Unit := do
  let views := Query.Cursor.fixed (id : AccountView → AccountView) p.ix p.pid
  (receiveInput p v.market).run v out views
  (claim false).toAfterSigned sig () slot v.mergeable p
  let needed := shortfall v.market out v.available
  (claim true).toAfterSigned sig () slot needed p
  (payOutput p v.market).run v out views

end Swap
end Percolator.Futarchy.Live
