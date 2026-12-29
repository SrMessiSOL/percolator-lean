import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import Percolator.Futarchy.Impl.Resolve

/-! Each collateral asset has its own vault and pair of outcome mints.
    Only the vault PDA can mint claims or release their backing. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Claims
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt

svm_struct Vault marker "FCLM" where
  | bump : u8 @ 4
  | status : u8 @ 5
  | reserved : u16 @ 6
  | locked : u64 @ 8
  | decision : pubkey @ 16
  | collateralMint : pubkey @ 48
  | collateralVault : pubkey @ 80
  | passMint : pubkey @ 112
  | failMint : pubkey @ 144

abbrev bad := Err.invalidAccountData
abbrev vaultTag : UInt32 := 0x4D4C4346 -- FCLM in little endian

@[inline] def authorityOf {n : Nat} (record auth : Fin n) : PdaCheck (Fin n) where
  tag := vaultTag
  seed1 := .account record
  account := auth
  err := bad

@[inline] def mintSpec {ι : Type} : AccountSpec ι where
  minSize := 82
  exactSize := some 82

@[inline] def tokens {ι : Type} (mint : ι) (write : Bool) : AccountSpec ι where
  owner := .ownerOf mint
  minSize := 165
  exactSize := some 165
  writable := write

@[inline] def checkMint {n l : Nat} (mint : Fin n) : Query (Fin n) l Unit := do
  requireKeyEqConst (.owner mint) splTokenProgId bad
  check ((← lamports mint) > 0) bad
  check ((← byte mint 45) == 1) bad

@[inline] def custody {n l : Nat} (acct mint : Fin n) (who : Key (Fin n)) :
    Query (Fin n) l Unit := do
  check (← same (.field acct 0) (.account mint)) bad
  check (← same (.field acct 32) who) bad
  check ((← tag acct 72) == 0) bad
  check ((← byte acct 108) == 1) bad
  check ((← tag acct 109) == 0) bad
  check ((← tag acct 129) == 0) bad

/-- Claims start at zero supply and use the same units as the backing asset.
    Neither outcome can be frozen. -/
@[inline] def freshClaim {n l : Nat} (mint auth : Fin n) (decimals : UInt8) :
    Query (Fin n) l Unit := do
  checkMint mint
  check ((← tag mint 0) == 1) bad
  check (← same (.field mint 4) (.account auth)) bad
  check ((← word mint 36) == 0) bad
  check ((← byte mint 44) == decimals) bad
  check ((← tag mint 46) == 0) bad

accounts Init := record, decision, collateralMint, collateralVault, passMint, failMint, authority

structure Terms where
  market : Pubkey
  backing : Pubkey
  escrow : Pubkey
  pass : Pubkey
  fail : Pubkey

open Init in
/-- Op 2. The new record signs once. Only subsequent splits count as locked collateral. -/
@[inline] def initHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 1 Terms Unit where
  targets := fun _ => record
  specs := [(record, {signer := true, writable := true, owner := .program, tag := some (0, 0),
                      minSize := Vault.size, exactSize := some Vault.size}),
    (decision, Decision.account {}), (collateralMint, mintSpec),
    (collateralVault, tokens collateralMint false), (passMint, mintSpec), (failMint, mintSpec)]
  distinct := [(collateralMint, passMint), (collateralMint, failMint), (passMint, failMint)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← lamports record) > 0) bad
    check ((← lamports decision) > 0) bad
    check ((← Decision.q.outcome decision) == 0) bad
    checkMint collateralMint
    custody collateralVault collateralMint (.account authority)
    let decimals ← byte collateralMint 44
    freshClaim passMint authority decimals
    freshClaim failMint authority decimals
    return ⟨← readKey decision, ← readKey collateralMint, ← readKey collateralVault,
      ← readKey passMint, ← readKey failMint⟩
  compute := fun _ _ => pure ()
  fields := fun _ v _ _ =>
    Vault.init { bump := sig.bump, status := 0, reserved := 0, locked := 0
                 decision := v.market, collateralMint := v.backing, collateralVault := v.escrow
                 passMint := v.pass, failMint := v.fail }
  event := fun _ _ _ => ⟨2, 0, 0, 0, 0⟩

end Percolator.Futarchy.Claims
