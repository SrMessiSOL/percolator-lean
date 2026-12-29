import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm

/-! The spot pool owns two pre-funded SPL vaults. The DAO signs the pairing of
    mints, vaults and treasury accounts. A separate balance for each fee asset
    keeps the DAO's claim out of the pricing curve. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Spot
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt

svm_struct Pool marker "FSPT" where
  | bump : u8 @ 4
  | active : u8 @ 5
  | reserved : u16 @ 6
  | bps : u64 @ 8
  | base : u64 @ 16
  | quote : u64 @ 24
  | baseFees : u64 @ 32
  | quoteFees : u64 @ 40
  | dao : pubkey @ 48
  | baseMint : pubkey @ 80
  | quoteMint : pubkey @ 112
  | baseVault : pubkey @ 144
  | quoteVault : pubkey @ 176
  | baseTreasury : pubkey @ 208
  | quoteTreasury : pubkey @ 240
  | decision : pubkey @ 272
  | baseClaims : pubkey @ 304
  | quoteClaims : pubkey @ 336
  | passBase : u64 @ 368
  | passQuote : u64 @ 376
  | passBaseFees : u64 @ 384
  | passQuoteFees : u64 @ 392
  | failBase : u64 @ 400
  | failQuote : u64 @ 408
  | failBaseFees : u64 @ 416
  | failQuoteFees : u64 @ 424
  | minBase : u64 @ 432
  | minQuote : u64 @ 440
  | passCoin : pubkey @ 448
  | failCoin : pubkey @ 480
  | passCash : pubkey @ 512
  | failCash : pubkey @ 544
  | interval : u64 @ 576
  | delaySlots : u64 @ 584
  | initialLo : u64 @ 592
  | initialHi : u64 @ 600
  | capLo : u64 @ 608
  | capHi : u64 @ 616
  | startSlot : u64 @ 624
  | lastSlot : u64 @ 632
  | pObsLo : u64 @ 640
  | pObsHi : u64 @ 648
  | pSumLo : u64 @ 656
  | pSumHi : u64 @ 664
  | fObsLo : u64 @ 672
  | fObsHi : u64 @ 680
  | fSumLo : u64 @ 688
  | fSumHi : u64 @ 696
  | sObsLo : u64 @ 704
  | sObsHi : u64 @ 712
  | sSumLo : u64 @ 720
  | sSumHi : u64 @ 728

abbrev bad := Err.invalidAccountData
abbrev vaultTag : UInt32 := 0x54505346 -- FSPT in little endian

@[inline] def authorityOf {n : Nat} (pool auth : Fin n) : PdaCheck (Fin n) where
  tag := vaultTag
  seed1 := .account pool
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

/-- Classic SPL, initialized and spendable only by the named owner. -/
@[inline] def custody {n l : Nat} (acct mint : Fin n) (who : Key (Fin n)) :
    Query (Fin n) l Unit := do
  check (← same (.field acct 0) (.account mint)) bad
  check (← same (.field acct 32) who) bad
  check ((← tag acct 72) == 0) bad
  check ((← byte acct 108) == 1) bad
  check ((← tag acct 109) == 0) bad
  check ((← tag acct 129) == 0) bad

/-- The direct curve is available between decisions. It must never bypass
    the combined spot and conditional pricing rule during an active proposal. -/
@[inline] def idle {n l : Nat} (pool : Fin n) : Query (Fin n) l Unit := do
  check (((← word pool 0) >>> 40) == 0) bad

accounts Init := pool, dao, baseMint, quoteMint, baseVault, quoteVault, baseTreasury, quoteTreasury, authority

structure Terms where
  rate : UInt64
  x : UInt64
  y : UInt64
  owner : Pubkey
  mintA : Pubkey
  mintB : Pubkey
  vaultA : Pubkey
  vaultB : Pubkey
  treasuryA : Pubkey
  treasuryB : Pubkey
  minBase : UInt64
  minQuote : UInt64

@[inline] def initWith {n : Nat}
    (pool dao baseMint quoteMint baseVault quoteVault baseTreasury quoteTreasury authority : Fin n)
    (sig : PdaSigner (Fin n)) (_ : UInt64) : Handler 1 (Fin n) 25 Terms Unit where
  targets := fun _ => pool
  specs := [(pool, {signer := true, writable := true, owner := .program, tag := some (0, 0),
                    minSize := Pool.size, exactSize := some Pool.size}),
    (dao, {signer := true}), (baseMint, mintSpec), (quoteMint, mintSpec),
    (baseVault, tokens baseMint false), (quoteVault, tokens quoteMint false),
    (baseTreasury, tokens baseMint false), (quoteTreasury, tokens quoteMint false)]
  distinct := [(baseMint, quoteMint), (baseVault, baseTreasury), (quoteVault, quoteTreasury), (dao, authority)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 25) Err.invalidInstructionData
    checkMint baseMint
    checkMint quoteMint
    custody baseVault baseMint (.account authority)
    custody quoteVault quoteMint (.account authority)
    custody baseTreasury baseMint (.account dao)
    custody quoteTreasury quoteMint (.account dao)
    let x ← word baseVault 64
    let y ← word quoteVault 64
    let rate ← arg 1
    check (x > 0 && y > 0 && rate <= 10000) Err.invalidArgument
    return ⟨rate, x, y, ← readKey dao, ← readKey baseMint, ← readKey quoteMint,
      ← readKey baseVault, ← readKey quoteVault, ← readKey baseTreasury, ← readKey quoteTreasury,
      ← arg 9, ← arg 17⟩
  compute := fun _ _ => pure ()
  fields := fun _ v _ _ => Pool.set [.header sig.bump 0 0, .bps v.rate,
    .base v.x, .quote v.y, .baseFees 0, .quoteFees 0, .dao v.owner, .baseMint v.mintA,
    .quoteMint v.mintB, .baseVault v.vaultA, .quoteVault v.vaultB,
    .baseTreasury v.treasuryA, .quoteTreasury v.treasuryB, .minBase v.minBase, .minQuote v.minQuote]
  event := fun v _ _ => ⟨0, v.rate, v.x, v.y, 0⟩

open Init in
@[inline] def initHandler (sig : PdaSigner (Fin count)) (now : UInt64) : Handler 1 (Fin count) 25 Terms Unit :=
  initWith pool dao baseMint quoteMint baseVault quoteVault baseTreasury quoteTreasury authority sig now

end Percolator.Futarchy.Spot
