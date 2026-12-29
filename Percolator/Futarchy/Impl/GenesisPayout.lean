import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Futarchy.Impl.GenesisBook

/-! Only the elected allocation can spend the initial COIN issue.
    Claims and expiry share the same immutable vault and slot deadline. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Spot (tokens mintSpec)

structure PayoutWindow where
  remaining : UInt64
  deadline : UInt64

@[inline] def payoutWindow {n : Nat} (book vault mint authority : Fin n) (bump : UInt8) :
    Query (Fin n) 1 PayoutWindow := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  check ((← Book.q.phase book) == 1) refused
  check ((← Book.q.bump book) == bump) refused
  check (← same (Book.q.mint book) (.account mint)) refused
  check (← same (Book.q.vault book) (.account vault)) refused
  Spot.checkMint mint
  Spot.custody vault mint (.account authority)
  let remaining ← Book.q.remaining book
  check (remaining <= (← word vault 64)) refused
  return ⟨remaining, ← Book.q.deadline book⟩

accounts Claim := book, entry, recipient, vault, mint, dest, authority, tokenProgram

structure Award where
  window : PayoutWindow
  lp : UInt8
  amount : UInt64
  decimals : UInt8

namespace Claim

/-- A user must sign for their own wallet. Anyone may crank the DAO
    allocation, which can only land in the designated COIN vault. -/
@[noinline] def permitted (lp : UInt8) (signed named owner chosen pinned lpOwner : Bool) : Bool :=
  if lp == 1 then chosen && pinned && lpOwner else signed && named && owner

@[inline] def transfer (bump : UInt8) : SplTransferCall (Fin count) Award UInt64 where
  tokProg := tokenProgram
  src := vault
  mint := mint
  dst := dest
  auth := .pda authority bookTag book (fun _ => bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

end Claim

open Claim in
@[inline] def claimHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 1 Award UInt64 where
  targets := DslBranch.vec2 book entry
  specs := [(book, Book.account {writable := true}), (entry, Entry.account {writable := true}),
    (mint, mintSpec), (vault, tokens mint true), (dest, tokens mint true)]
  distinct := [(book, entry), (vault, dest)]
  errAlias := Err.invalidArgument
  read := do
    let w ← payoutWindow book vault mint authority sig.bump
    check (← same (Entry.q.plan entry) (Book.q.winner book)) refused
    check ((← Entry.q.claimed entry) == 0) refused
    let lp ← Entry.q.lp entry
    check (lp <= 1) refused
    check (← same (.field dest 0) (.account mint)) refused
    check ((← byte dest 108) == 1) refused
    check (permitted lp (← signer recipient)
      (← same (Entry.q.recipient entry) (.account recipient))
      (← same (.field dest 32) (.account recipient))
      (← same (Entry.q.recipient entry) (.account dest))
      (← same (Book.q.lpVault book) (.account dest))
      (← same (.field dest 32) (Book.q.lpAuthority book))) refused
    return ⟨w, lp, ← Entry.q.amount entry, ← byte mint 44⟩
  compute := fun v slot => do
    Scalar.require (slot < v.window.deadline) refused
    Scalar.require (v.amount > 0) refused
    DslArith.checkedSub v.window.remaining v.amount
  fields := fun i v _ left => DslBranch.vec2
    (Book.set [.remaining left]) (Entry.set [.header v.lp 1 0]) i
  after := fun v _ left p => (transfer sig.bump).run v left p
  event := fun v _ left => ⟨31, v.lp.toUInt64, v.amount, left, v.window.deadline⟩

accounts Expire := book, vault, mint, authority, tokenProgram

open Expire in
@[inline] def burnRemainder : BoundCpiSpecExt (Fin count) PayoutWindow Unit :=
  .unsigned (.const splTokenProgId) tokenProgram 256 16
    (fun v _ _ => .u8 8 (.u64 v.remaining .nil))
    (fun _ _ _ => .cons vault true false <| .cons mint true false <| .cons authority false true .nil)

open Expire in
/-- An unsolicited transfer or a later emission cannot increase the burn. -/
@[inline] def expireHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 1 (Fin count) 1 PayoutWindow Unit where
  targets := fun _ => book
  specs := [(book, Book.account {writable := true}), (mint, {mintSpec with writable := true}),
    (vault, tokens mint true)]
  errAlias := Err.invalidArgument
  read := payoutWindow book vault mint authority sig.bump
  compute := fun v slot => Scalar.require (v.deadline <= slot) refused
  fields := fun _ _ _ _ => Book.set [.header sig.bump 2 0, .remaining 0]
  after := burnRemainder.toAfterSigned sig
  event := fun v slot _ => ⟨32, slot, v.remaining, v.deadline, 0⟩

end Percolator.Futarchy.Genesis
