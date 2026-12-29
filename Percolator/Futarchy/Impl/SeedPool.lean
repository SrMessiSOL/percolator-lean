import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslWritesExt
import Percolator.Futarchy.Impl.SpotPool
import Percolator.Futarchy.Impl.FeeAuction

/-! Reserve one pool before bidding starts. FUND is deliberately distinct
    from FSPT, so the ordinary spot and decision handlers cannot use it.
    The only transition to FSPT funds both sides in the same instruction. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Seed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Spot (Pool)

abbrev fundingMarker : UInt32 := 0x444E5546 -- FUND

accounts Bind := pool, dao, baseMint, quoteMint, baseVault, quoteVault, baseTreasury,
  quoteTreasury, authority, config

structure Binding where
  terms : Spot.Terms
  poolKey : Pubkey
  goal : UInt64

open Percolator.Futarchy.Seed.Bind in
/-- Op 6. The DAO, unused pool and Reward config sign the immutable
    association. The threshold is in quote atoms on the LP side alone. -/
@[inline] def bindHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 33 Binding Unit where
  targets := DslBranch.vec2 pool config
  specs := [(pool, {signer := true, writable := true, owner := .program,
                    tag := some (0, 0), minSize := Pool.size, exactSize := some Pool.size}),
    (config, {signer := true, writable := true, owner := .program,
              tag := some (0, Percolator.Reward.Rec.Reward.marker),
              minSize := configSize, exactSize := some configSize}),
    (dao, {signer := true}), (baseMint, Spot.mintSpec), (quoteMint, Spot.mintSpec),
    (baseVault, Spot.tokens baseMint false), (quoteVault, Spot.tokens quoteMint false),
    (baseTreasury, Spot.tokens baseMint false), (quoteTreasury, Spot.tokens quoteMint false)]
  distinct := [(pool, config), (baseMint, quoteMint), (baseVault, baseTreasury),
    (quoteVault, quoteTreasury), (dao, authority)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 33) Err.invalidInstructionData
    check ((← word config goalOff) == 0) Spot.bad
    check ((← word config Percolator.Reward.Rec.Reward.activeEpochIdOff) == 0) Spot.bad
    check (← same (.field config Percolator.Reward.Rec.Reward.targetMintOff) (.account baseMint)) Spot.bad
    check (← same (.field config Percolator.Reward.Rec.Reward.quoteMintOff) (.account quoteMint)) Spot.bad
    check (!(← keyEqConst (.account baseMint) nativeMintPubkey)) Spot.bad
    check (!(← keyEqConst (.account quoteMint) nativeMintPubkey)) Spot.bad
    Spot.checkMint baseMint
    Spot.checkMint quoteMint
    Spot.custody baseVault baseMint (.account authority)
    Spot.custody quoteVault quoteMint (.account authority)
    Spot.custody baseTreasury baseMint (.account dao)
    Spot.custody quoteTreasury quoteMint (.account dao)
    check ((← lamports baseVault) > 0 && (← lamports quoteVault) > 0) Spot.bad
    let rate ← arg 1
    let goal ← arg 25
    check (rate <= 10000 && goal > 0) Err.invalidArgument
    return ⟨⟨rate, 0, 0, ← readKey dao, ← readKey baseMint, ← readKey quoteMint,
      ← readKey baseVault, ← readKey quoteVault, ← readKey baseTreasury, ← readKey quoteTreasury,
      ← arg 9, ← arg 17⟩, ← readKey pool, goal⟩
  compute := fun _ _ => pure ()
  fields := fun i v _ _ =>
    let t := v.terms
    DslBranch.vec2
      (Writes.putU32InWord 0 fundingMarker sig.bump.toUInt32 <|
        Pool.set [.bps t.rate, .base 0, .quote 0, .baseFees 0, .quoteFees 0, .dao t.owner,
          .baseMint t.mintA, .quoteMint t.mintB, .baseVault t.vaultA, .quoteVault t.vaultB,
          .baseTreasury t.treasuryA, .quoteTreasury t.treasuryB, .minBase t.minBase,
          .minQuote t.minQuote, .interval 0])
      (Writes.put goalOff v.goal <| .put matchedOff 0 <| .put coinOff 0 <|
        .putPubkey poolOff v.poolKey .nil) i
  event := fun v _ _ => ⟨6, v.terms.rate, v.goal, 0, 0⟩

accounts Activate := config, pool, authority, escrow, quoteVault, baseDest, quoteDest, token

structure Funding where
  bump : UInt8
  coins : UInt64
  matched : UInt64
  goal : UInt64
  baseBalance : UInt64
  quoteBalance : UInt64
  pending : UInt64
  active : UInt64
  rollover : UInt64

namespace Activate

/-- Compare the four key words away from the vault checks to keep replay linear. -/
@[noinline] def classicToken (key : Pubkey) : Bool :=
  DslArith.pubkeyEq4 key splTokenProgId

@[inline] def wallet : AccountSpec (Fin count) where
  owner := .account token
  minSize := 165
  exactSize := some 165
  writable := true

@[inline] def send (src dst : Fin count) (amount : Funding → UInt64) :
    BoundCpiSpecExt (Fin count) Funding Unit :=
  -- The read phase checks the full key once. Both transfers use that same account.
  .unsigned (.account token) token 256 16
    (fun v _ _ => .u8 3 (.u64 (amount v) .nil))
    (fun _ _ _ => .cons src true false <| .cons dst true false <| .cons authority false true .nil)

end Activate

open Activate in
/-- Op 28. The config, not the caller or the actual vault balances, sets the
    opening reserves. The remaining quote must cover even unclaimed payouts,
    the open auction and the money carried into subsequent auctions. -/
@[inline] def activateHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 1 Funding Unit where
  targets := fun _ => pool
  specs := [(config, {owner := .program, tag := some (0, Percolator.Reward.Rec.Reward.marker),
                      minSize := configSize, exactSize := some configSize}),
    (pool, {owner := .program, writable := true, tag := some (0, fundingMarker),
            minSize := Pool.size, exactSize := some Pool.size}),
    (escrow, wallet), (quoteVault, wallet), (baseDest, wallet), (quoteDest, wallet)]
  distinct := [(escrow, baseDest), (quoteVault, quoteDest), (escrow, quoteVault), (baseDest, quoteDest)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (classicToken (← readKey token)) Err.incorrectProgramId
    check (← same (.field config poolOff) (.account pool)) Spot.bad
    check (← same (.field config Percolator.Reward.Rec.Reward.targetEscrowOff) (.account escrow)) Spot.bad
    check (← same (.field config Percolator.Reward.Rec.Reward.quoteVaultOff) (.account quoteVault)) Spot.bad
    check (← same (Pool.q.baseVault pool) (.account baseDest)) Spot.bad
    check (← same (Pool.q.quoteVault pool) (.account quoteDest)) Spot.bad
    return ⟨← Pool.q.bump pool, ← word config coinOff, ← word config matchedOff, ← word config goalOff,
      ← word escrow 64, ← word quoteVault 64,
      ← word config Percolator.Reward.Rec.Reward.pendingClaimsOff,
      ← word config Percolator.Reward.Rec.Reward.activeQuoteOff,
      ← word config Percolator.Reward.Rec.Reward.rolloverOff⟩
  compute := fun v _ => do
    Scalar.require (v.goal > 0) Err.invalidArgument
    Scalar.require (v.matched >= v.goal) Err.invalidArgument
    Scalar.require (v.coins > 0) Err.invalidArgument
    Scalar.require (v.coins <= v.baseBalance) Spot.bad
    let left ← Scalar.sub v.quoteBalance v.matched
    let available ← Scalar.sub left v.pending
    let spare ← Scalar.sub available v.active
    Scalar.require (v.rollover <= spare) Spot.bad
  fields := fun _ v _ _ => Pool.set [.header v.bump 0 0, .base v.coins, .quote v.matched]
  after := fun v slot u p => do
    (send escrow baseDest Funding.coins).toAfterSigned sig v slot u p
    (send quoteVault quoteDest Funding.matched).toAfterSigned sig v slot u p
  event := fun v _ _ => ⟨28, v.coins, v.matched, v.goal, 0⟩

end Percolator.Futarchy.Seed
