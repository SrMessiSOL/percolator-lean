import LeanSVM.Verify.DslArith
import Percolator.Futarchy.Impl.SpotPool
import Percolator.Futarchy.Impl.Resolve

/-! Each signed COIN deposit backs exactly one decision. A sponsor can
    retract before the DAO activates that decision, then only after its
    outcome is recorded. Stake is independent of the proposal payload. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Admission
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator.Incentives (GovProposal)
open Percolator.Futarchy.Spot (Pool tokens mintSpec)

svm_struct Ticket marker "FLCK" where
  | bump : u8 @ 4
  | status : u8 @ 5
  | reserved : u16 @ 6
  | quantity : u64 @ 8
  | decision : pubkey @ 16
  | owner : pubkey @ 48
  | mint : pubkey @ 80
  | vault : pubkey @ 112

abbrev vaultTag : UInt32 := 0x4b434c46 -- FLCK

@[inline] def authorityOf {n : Nat} (ticket auth : Fin n) : PdaCheck (Fin n) where
  tag := vaultTag
  seed1 := .account ticket
  account := auth
  err := refused

accounts Bond := ticket, proposal, decision, pool, owner, coins, mint, vault, authority, tokenProgram

structure State where
  total : UInt64
  deadline : UInt64
  outcome : UInt8
  active : UInt8
  attached : Bool
  decimals : UInt8

structure Deposit where
  state : State
  amount : UInt64
  market : Pubkey
  sponsor : Pubkey
  coin : Pubkey
  escrow : Pubkey

structure Refund where
  state : State
  amount : UInt64
  bump : UInt8

open Bond

/-- The active decision is identified by the pool, independently of the slot.
    A second proposal of this DAO cannot block a refund for the first. -/
@[inline] def binding {l : Nat} : Query (Fin count) l State := do
  check (← same (Decision.q.proposal decision) (.account proposal)) refused
  check (← same (Decision.q.pool decision) (.account pool)) refused
  check (← same (Decision.q.realm decision) (GovProposal.q.realm proposal)) refused
  check (← same (Decision.q.realm decision) (Pool.q.dao pool)) refused
  check ((← Decision.q.proposalId decision) == (← GovProposal.q.proposalId proposal)) refused
  let endSlot ← Decision.q.endSlot decision
  check (endSlot == (← GovProposal.q.votingEndSlot proposal)) refused
  check (← same (Pool.q.baseMint pool) (.account mint)) refused
  Spot.checkMint mint
  check ((← tag mint 46) == 0) refused
  Spot.custody vault mint (.account authority)
  check (← same (.field coins 0) (.account mint)) refused
  check (← same (.field coins 32) (.account owner)) refused
  return ⟨← Decision.q.lockedCoin decision, endSlot, ← Decision.q.outcome decision, ← Pool.q.active pool,
    ← same (Pool.q.decision pool) (.account decision), ← byte mint 44⟩

abbrev specs : List (Fin count × AccountSpec (Fin count)) :=
  [(proposal, proposalSpec false), (decision, Decision.account {writable := true}),
   (pool, Pool.account {}), (owner, {signer := true}), (mint, mintSpec),
   (coins, tokens mint true), (vault, tokens mint true)]

abbrev distinct : List (Fin count × Fin count) :=
  [(ticket, decision), (coins, vault), (owner, authority)]

@[inline] def deposit : SplTransferCall (Fin count) Deposit UInt64 where
  tokProg := tokenProgram
  src := coins
  mint := mint
  dst := vault
  auth := .signer owner
  amount := fun v _ => v.amount
  decimals := fun v => v.state.decimals
  programs := .classic

@[inline] def payBack : SplTransferCall (Fin count) Refund UInt64 where
  tokProg := tokenProgram
  src := vault
  mint := mint
  dst := coins
  auth := .pda authority vaultTag ticket (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.state.decimals
  programs := .classic

@[inline] def engaged (s : State) : Bool := s.active != 0 && s.attached

/-- Op 34. The signer locks a positive amount in a fresh ticket.
    Incoming transfers to a vault alone never increase the admission total. -/
@[inline] def lockHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 9 Deposit UInt64 where
  targets := DslBranch.vec2 ticket decision
  specs := (ticket, {signer := true, writable := true, owner := .program, tag := some (0, 0),
                     minSize := Ticket.size, exactSize := some Ticket.size}) :: specs
  distinct := distinct
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    check ((← GovProposal.q.passed proposal) == 0) refused
    check ((← GovProposal.q.pad proposal) == 0) refused
    return ⟨← binding, ← arg 1, ← readKey decision, ← readKey owner, ← readKey mint, ← readKey vault⟩
  compute := fun v slot => do
    Scalar.require (slot < v.state.deadline) refused
    Scalar.require (v.state.outcome == 0) refused
    Scalar.require (!engaged v.state) refused
    Scalar.require (v.amount > 0) Err.invalidArgument
    checkedAdd v.state.total v.amount
  fields := fun i v _ total => DslBranch.vec2
    (Ticket.init { bump := sig.bump, status := 0, reserved := 0, quantity := v.amount,
                   decision := v.market, owner := v.sponsor, mint := v.coin, vault := v.escrow })
    (Decision.set [.lockedCoin total]) i
  after := fun v _ total p => deposit.run v total p
  event := fun v _ total => ⟨34, v.amount, total, 0, 0⟩

/-- Op 35. The sponsor withdraws a whole ticket. The spent ticket retains
    its marker. Expiration alone never unlocks a live decision. -/
@[inline] def releaseHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 1 Refund UInt64 where
  targets := DslBranch.vec2 ticket decision
  specs := (ticket, Ticket.account {writable := true}) :: specs
  distinct := distinct
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Ticket.q.decision ticket) (.account decision)) refused
    check (← same (Ticket.q.owner ticket) (.account owner)) refused
    check (← same (Ticket.q.mint ticket) (.account mint)) refused
    check (← same (Ticket.q.vault ticket) (.account vault)) refused
    check ((← Ticket.q.bump ticket) == sig.bump) refused
    return ⟨← binding, ← Ticket.q.quantity ticket, sig.bump⟩
  compute := fun v _ => do
    Scalar.require (v.state.outcome <= 2) refused
    Scalar.require (!(engaged v.state && v.state.outcome == 0)) refused
    Scalar.require (v.amount > 0) refused
    checkedSub v.state.total v.amount
  fields := fun i _ _ total => DslBranch.vec2
    (Ticket.set [.quantity 0]) (Decision.set [.lockedCoin total]) i
  after := fun v _ total p => payBack.run v total p
  event := fun v _ total => ⟨35, v.amount, total, 0, 0⟩

end Percolator.Futarchy.Admission
