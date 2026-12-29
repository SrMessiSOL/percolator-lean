import Percolator.Futarchy.Impl.GenesisBook
import LeanSVM.Verify.DslBoundCpiExt

/-! A book has one distributor PDA. Its owner becomes Incentives when
    the elected LP row has been paid. The caller contributes rent only. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Genesis.Emissions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

private abbrev zero : Pubkey := ⟨0, 0, 0, 0⟩

structure Terms where
  initial : UInt64
  ramp : UInt64
  terminal : UInt64
  slots : UInt64
  delay : UInt64
  maxTargets : UInt64
  insuranceWeight : UInt64
  bufferWeight : UInt64

accounts Activate := book, plan, row, insurance, buffer, coin, distributor, auth,
  insuranceTarget, bufferTarget, payer, sys, inc
open Activate

@[inline] def distributorOf {n : Nat} (parent cfg : Fin n) : PdaCheck (Fin n) where
  tag := 0x636e6967 -- ginc
  seed1 := .account parent
  account := cfg

@[inline] def distributorCheck := distributorOf book distributor

structure Election where
  terms : Terms
  realm : Pubkey
  receiptProgram : Pubkey
  governance : Pubkey
  program : Pubkey

@[inline, dsl_unroll] def keyBytes (k : Pubkey) (rest : IxBytes) : IxBytes :=
  .u64 k.w0 <| .u64 k.w1 <| .u64 k.w2 <| .u64 k.w3 rest

@[inline] def allocate : BoundCpiSpecExt (Fin count) Unit Unit :=
  .unsigned (.const zero) sys 112 16
    (fun _ _ _ => .u32 8 <| .u64 208 .nil)
    (fun _ _ _ => .cons distributor true true .nil)

@[inline] def assign : BoundCpiSpecExt (Fin count) Election Unit :=
  .unsigned (.const zero) sys 112 40
    (fun v _ _ => .u32 1 <| keyBytes v.program .nil)
    (fun _ _ _ => .cons distributor true true .nil)

@[inline] def initCpi : BoundCpiSpecExt (Fin count) Election Unit :=
  .unsigned (.field book Book.incProgramOff) inc 256 120
    (fun v _ _ =>
      .u8 0 <| .u64 v.terms.initial <| .u64 v.terms.ramp <| .u64 v.terms.terminal <|
      .u64 v.terms.slots <| .u64 v.terms.delay <| .u64 v.terms.maxTargets <|
      keyBytes v.governance <| keyBytes v.realm .nil)
    (fun _ _ _ => .cons distributor true true <| .cons coin false false <| .cons auth false false .nil)

@[inline, dsl_unroll] def addPool (isBuffer : Bool) : BoundCpiSpecExt (Fin count) Election Unit :=
  .unsigned (.field book Book.incProgramOff) inc 400 48
    (fun v _ _ => .u8 5 <| .u8 (if isBuffer then 2 else 1) <| keyBytes v.receiptProgram <|
      .u64 (if isBuffer then v.terms.bufferWeight else v.terms.insuranceWeight) <|
      .u8 (if isBuffer then 1 else 0) .nil)
    (fun _ _ _ => .cons distributor true true <|
      .cons (if isBuffer then bufferTarget else insuranceTarget) true false <|
      .cons payer true true <| .cons sys false false <|
      .cons (if isBuffer then buffer else insurance) false false .nil)

-- Keep the signer and writable checks in a small call before the five
-- consecutive CPIs. This limits the live cursor state at branch joins.
@[noinline] def permissions (funding config first second : AccountView) : SolanaM Unit := do
  AccountView.requireSigner funding
  AccountView.requireWritable funding
  AccountView.requireWritable config
  AccountView.requireWritable first
  AccountView.requireWritable second
  SolanaM.require ((← AccountView.dataLen config) == 0) refused

/-- Op 40. Supply the missing rent for the 208-byte PDA via a preceding
    System transfer. Allocate, assign, initialize and add both targets in a
    single instruction. A failed target registration rolls back every call. -/
@[inline] def activate (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Election Unit where
  targets := nofun
  specs := [(book, Book.account {}), (plan, Plan.account {}), (row, Entry.account {})]
  distinct := [(payer, distributor), (insuranceTarget, bufferTarget), (insurance, buffer)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    -- Both System invocations bind sys to the all-zero program id.
    check (← same (.owner distributor) (.account sys)) refused
    check (0 < (← Book.q.phase book)) refused
    check (← same (Book.q.winner book) (.account plan)) refused
    check (← same (Plan.q.book plan) (.account book)) refused
    check (← same (Entry.q.plan row) (.account plan)) refused
    check ((← Entry.q.lp row) == 1) refused
    check ((← Entry.q.claimed row) == 1) refused
    check (← same (Entry.q.recipient row) (Book.q.lpVault book)) refused
    check (← same (Book.q.insurance book) (.account insurance)) refused
    check (← same (Book.q.buffer book) (.account buffer)) refused
    check (← same (Book.q.mint book) (.account coin)) refused
    check (← same (Book.q.distributor book) (.account distributor)) refused
    check (← same (Book.q.mintAuthority book) (.account auth)) refused
    check (← same (Book.q.incProgram book) (.account inc)) refused
    return ⟨⟨← Plan.q.initialReward plan, ← Plan.q.ramp plan, ← Plan.q.terminal plan,
      ← Plan.q.epochSlots plan, ← Plan.q.delayEpochs plan, ← Plan.q.maxTargets plan,
      ← Plan.q.insuranceWeight plan, ← Plan.q.bufferWeight plan⟩,
      ← pubkeyField book Book.daoOff, ← pubkeyField book Book.insProgramOff, ← readOwner book, ← readKey inc⟩
  compute := fun _ _ => pure ()
  fields := nofun
  after := fun v slot u p => do
    permissions (p.slot payer) (p.slot distributor) (p.slot insuranceTarget) (p.slot bufferTarget)
    allocate.toAfterSigned sig () slot u p
    assign.toAfterSigned sig v slot u p
    initCpi.toAfterSigned sig v slot u p
    (addPool false).toAfterSigned sig v slot u p
    (addPool true).toAfterSigned sig v slot u p
  event := fun v slot _ => ⟨40, slot, v.terms.initial, v.terms.insuranceWeight, v.terms.bufferWeight⟩

end Percolator.Futarchy.Genesis.Emissions
