import LeanSVM.Verify.CreateHandlerForm
import Percolator.Futarchy.Impl.GenesisBook

/-! Bind the initial COIN issue, its disjoint LP vault and the two risk pools. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslMultiWrite
open Percolator.Futarchy.Spot (mintSpec tokens)

accounts Begin := book, dao, mint, vault, authority, quote, insurance, buffer, insProgram,
  pool, lpVault, lpAuthority, distributor, mintAuthority, incProgram

structure Issue where
  supply : UInt64
  start : UInt64
  width : UInt64
  delay : UInt64
  duration : UInt64
  dao : Pubkey
  mint : Pubkey
  vault : Pubkey
  quote : Pubkey
  insurance : Pubkey
  buffer : Pubkey
  insProgram : Pubkey
  pool : Pubkey
  lpVault : Pubkey
  lpAuthority : Pubkey
  distributor : Pubkey
  mintAuthority : Pubkey
  incProgram : Pubkey

structure Calendar where
  depositEnd : UInt64
  voteEnd : UInt64
  triggerEnd : UInt64

@[inline] def calendar (a : Issue) (slot : UInt64) : Scalar Calendar := do
  Scalar.require (slot <= a.start) refused
  Scalar.require (0 < a.width && a.width <= a.delay) refused
  Scalar.require (0 < a.duration) refused
  let depositEnd ← Scalar.add a.start a.width
  let voteEnd ← Scalar.add a.start a.delay
  let triggerEnd ← Scalar.add voteEnd a.width
  return ⟨depositEnd, voteEnd, triggerEnd⟩

namespace Begin

@[inline] def mintPda : PdaCheck (Fin count) where
  tag := 0x6d636e69
  seed1 := .account distributor
  account := mintAuthority
  prog := .account incProgram

@[inline] def poolSpec : AccountSpec (Fin count) where
  owner := .account insProgram
  minSize := 168
  tag := some (0, 0x50534e49)

-- Toly's INSP records have a common DEX, Core, market, generation and quote.
@[inline] def linked : Query (Fin count) 33 Unit := do
  check ((← byte insurance 5) == 0) refused
  check ((← byte buffer 5) == 1) refused
  check (← same (.field insurance 24) (.field buffer 24)) refused
  check (← same (.field insurance 56) (.field buffer 56)) refused
  check (← same (.field insurance 88) (.field buffer 88)) refused
  check (← same (.field insurance 120) (.account quote)) refused
  check (← same (.field buffer 120) (.account quote)) refused
  check ((← word insurance 160) == (← word buffer 160)) refused

@[inline] def handler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 33 Issue Calendar where
  targets := fun _ => book
  specs := [(book, fresh Book.size),
    (dao, {signer := true, owner := .program, minSize := 88, tag := some (0, 0x4C525647)}),
    (mint, mintSpec), (quote, mintSpec),
    (vault, tokens mint false), (lpVault, tokens mint false), (insurance, poolSpec), (buffer, poolSpec)]
  distinct := [(vault, lpVault), (authority, lpAuthority), (insurance, buffer), (mint, quote)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 33) Err.invalidInstructionData
    check (← same (.field dao 8) (.account mint)) refused
    Spot.checkMint mint
    Spot.checkMint quote
    check ((← tag mint 46) == 0) refused
    check ((← tag mint 0) == 1) refused
    check (← same (.field mint 4) (.account mintAuthority)) refused
    Spot.custody vault mint (.account authority)
    Spot.custody lpVault mint (.account lpAuthority)
    let supply ← word mint 36
    check (supply > 0) refused
    check ((← word vault 64) == supply) refused
    check ((← word lpVault 64) == 0) refused
    linked
    return ⟨supply, ← arg 1, ← arg 9, ← arg 17, ← arg 25, ← readKey dao, ← readKey mint, ← readKey vault,
      ← readKey quote, ← readKey insurance, ← readKey buffer, ← readKey insProgram,
      ← readKey pool, ← readKey lpVault, ← readKey lpAuthority, ← readKey distributor,
      ← readKey mintAuthority, ← readKey incProgram⟩
  compute := calendar
  fields := fun _ a _ c => Book.set [.header sig.bump 0 0, .supply a.supply, .remaining a.supply,
    .principal 0, .voted 0, .start a.start, .depositEnd c.depositEnd, .voteEnd c.voteEnd,
    .triggerEnd c.triggerEnd, .claimSlots a.duration, .deadline 0, .dao a.dao, .mint a.mint,
    .vault a.vault, .quote a.quote, .insurance a.insurance, .buffer a.buffer,
    .insProgram a.insProgram, .pool a.pool, .lpVault a.lpVault, .lpAuthority a.lpAuthority,
    .distributor a.distributor, .mintAuthority a.mintAuthority, .incProgram a.incProgram]
  after := fun _ _ _ p => do
    let _ ← mintPda.run p
    let _ ← (Spot.authorityOf pool lpAuthority).run p
    pure ()
  event := fun a _ c => ⟨23, a.supply, a.start, c.depositEnd, c.voteEnd⟩
end Begin

accounts Register := ballot, payer, book, owner, system
namespace Register

@[inline] def create : CreateCall (Fin count) (Pubkey × Pubkey) Unit where
  address := { tag := 0x4c414247, seed1 := .account book, seed2 := .account owner, account := ballot }
  payer := payer
  system := system
  size := Ballot.size
  contents := fun a _ _ _ => Ballot.set [.header, .book a.1, .owner a.2,
    .principal 0, .weight 0, .insurance 0, .buffer 0]

@[inline] def handler (_ : UInt64) : Handler 0 (Fin count) 1 (Pubkey × Pubkey) Unit where
  targets := nofun
  specs := [(ballot, {writable := true}), (payer, {signer := true, writable := true}),
    (book, Book.account {}), (owner, {signer := true})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Book.q.phase book) == 0) refused
    return (← readKey book, ← readKey owner)
  compute := fun _ _ => pure ()
  fields := nofun
  event := fun _ _ _ => ⟨26, 0, 0, 0, 0⟩
end Register
end Percolator.Futarchy.Genesis
