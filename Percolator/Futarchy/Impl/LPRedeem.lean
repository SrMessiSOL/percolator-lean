import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Futarchy.Impl.LP

/-! Unmatched LP claims settle through exactly the same vault handler as
    a trader's claims. The PDA signs one fixed instruction to this program. -/
set_option autoImplicit false

namespace Percolator.Futarchy.LP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry
open Percolator.Futarchy.Spot (Pool)

accounts Redeem := pool, decision, authority, record, underlying, collateralMint, escrow, passMint,
  passTokens, failMint, failTokens, claimAuthority, tokenProgram, thisProgram

namespace Redeem

/-- The callee checks the decision, all SPL accounts and the vault authority,
    burns both balances and pays only the winner. No caller-defined CPI data. -/
@[inline] def claim : BoundCpiSpecExt (Fin count) Unit Unit :=
  .unsigned .program thisProgram 904 8 (fun _ _ _ => .u8 5 .nil)
    (fun _ _ _ =>
      .cons record true false <| .cons decision false false <| .cons authority false true <|
      .cons underlying true false <| .cons collateralMint false false <| .cons escrow true false <|
      .cons passMint true false <| .cons passTokens true false <| .cons failMint true false <|
      .cons failTokens true false <| .cons claimAuthority false false <| .cons tokenProgram false false .nil)

@[inline] def handler (isQuote : Bool) (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Unit Unit where
  targets := nofun
  specs := [(pool, Pool.account {}), (record, Claims.Vault.account {writable := true}),
    (decision, Decision.account {})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (((← word pool 0) >>> 40) == 1) refused
    check (← same (Pool.q.decision pool) (.account decision)) refused
    check (← same (if isQuote then Pool.q.quoteClaims pool else Pool.q.baseClaims pool)
      (.account record)) refused
    check (← same (if isQuote then Pool.q.quoteVault pool else Pool.q.baseVault pool)
      (.account underlying)) refused
    check (← same (if isQuote then Pool.q.passCash pool else Pool.q.passCoin pool)
      (.account passTokens)) refused
    check (← same (if isQuote then Pool.q.failCash pool else Pool.q.failCoin pool)
      (.account failTokens)) refused
  compute := fun _ _ => pure ()
  fields := nofun
  after := claim.toAfterSigned sig
  event := fun _ _ _ => ⟨if isQuote then 14 else 13, 0, 0, 0, 0⟩

end Redeem
end Percolator.Futarchy.LP
