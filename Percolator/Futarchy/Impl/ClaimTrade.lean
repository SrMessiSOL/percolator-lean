import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TokenWords
import Percolator.Futarchy.Impl.ClaimVault
import Percolator.Futarchy.Impl.ClaimMath

/-! One collateral mint per vault. The outcome is read from the program's
    settlement record. A caller never supplies a price, payout or winner. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Claims
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

accounts Move := record, decision, user, underlying, collateralMint, escrow, passMint, passTokens,
  failMint, failTokens, authority, tokenProgram

namespace Move

@[inline] def deposit : SplTransferCall (Fin count) Balances Plan where
  tokProg := tokenProgram
  src := underlying
  mint := collateralMint
  dst := escrow
  auth := .signer user
  amount := fun _ t => t.pay
  decimals := fun v => v.decimals
  programs := .classic

@[inline] def withdraw : SplTransferCall (Fin count) Balances Plan where
  tokProg := tokenProgram
  src := escrow
  mint := collateralMint
  dst := underlying
  auth := .pda authority vaultTag record (fun v => v.bump)
  amount := fun _ t => t.pay
  decimals := fun v => v.decimals
  programs := .classic

/-- Classic SPL MintTo for a split or Burn for a merge or redemption.
    Both actions have three accounts and the quantity is in atoms. -/
@[inline] def claimCall (issue : Bool) (mint wallet : Fin count) (amount : Plan → UInt64) :
    BoundCpiSpecExt (Fin count) Balances Plan :=
  .unsigned (.const splTokenProgId) tokenProgram 256 16
    (fun _ _ t => IxBytes.u8 (if issue then 7 else 8) (IxBytes.u64 (amount t) IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons (if issue then mint else wallet) true false <|
      BoundEntries.cons (if issue then wallet else mint) true false <|
      BoundEntries.cons (if issue then authority else user) false true BoundEntries.nil)

@[inline] def owned {l : Nat} (wallet mint : Fin count) : Query (Fin count) l Unit := do
  check (← same (.field wallet 0) (.account mint)) bad
  check (← same (.field wallet 32) (.account user)) bad

/-- Check each privilege separately before constructing the transfer plan. -/
@[inline] def writableTokens {l : Nat} : Query (Fin count) l Unit := do
  check (← writable underlying) bad
  check (← writable escrow) bad
  check (← writable passMint) bad
  check (← writable passTokens) bad
  check (← writable failMint) bad
  check (← writable failTokens) bad

/-- The only writable program record is the locked balance. Claims can be
    transferred independently, so redemption reads current SPL balances. -/
@[inline] def handler {l : UInt64} (op : UInt8) (quantity : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (_ : UInt64) : Handler 1 (Fin count) l Balances Plan where
  targets := fun _ => record
  specs := [(record, Vault.account {writable := true}), (decision, Decision.account {}),
    (user, {signer := true}), (collateralMint, mintSpec), (passMint, mintSpec), (failMint, mintSpec),
    (underlying, tokens collateralMint false), (escrow, tokens collateralMint false),
    (passTokens, tokens passMint false), (failTokens, tokens failMint false)]
  distinct := [(underlying, escrow), (passMint, failMint), (passTokens, failTokens)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == l) Err.invalidInstructionData
    check (((← word record 0) >>> 40) == 0) bad
    check (← same (Vault.q.decision record) (.account decision)) bad
    check (← same (Vault.q.collateralMint record) (.account collateralMint)) bad
    check (← same (Vault.q.collateralVault record) (.account escrow)) bad
    check (← same (Vault.q.passMint record) (.account passMint)) bad
    check (← same (Vault.q.failMint record) (.account failMint)) bad
    owned underlying collateralMint
    owned passTokens passMint
    owned failTokens failMint
    writableTokens
    return ⟨← Vault.q.locked record, ← Decision.q.outcome decision, ← quantity,
      ← word passTokens 64, ← word failTokens 64, ← byte collateralMint 44, sig.bump⟩
  compute := fun v _ => plan op v
  fields := fun _ _ _ t => Vault.set [.locked t.locked]
  after := fun v slot t p => do
    if op == 3 then
      deposit.run v t p
      (claimCall true passMint passTokens Plan.pass).toAfterSigned sig v slot t p
      (claimCall true failMint failTokens Plan.fail).toAfterSigned sig v slot t p
    else
      (claimCall false passMint passTokens Plan.pass).toAfter v slot t p
      (claimCall false failMint failTokens Plan.fail).toAfter v slot t p
      withdraw.run v t p
  event := fun _ _ t => ⟨op.toUInt64, t.pay, t.pass, t.fail, t.locked⟩

@[inline] def split := handler (l := 9) 3 (arg 1)
@[inline] def merge := handler (l := 9) 4 (arg 1)
@[inline] def redeem := handler (l := 1) 5 (Query.pure 0)

end Move
end Percolator.Futarchy.Claims
