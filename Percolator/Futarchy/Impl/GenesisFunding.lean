import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Futarchy.Impl.GenesisBook

/-! A ballot signs only for its owner's pool receipts. Insurance prices the
    shares, handles losses and applies its native cooldown and exit queue.
    Genesis counts the original quote principal in the two legs equally. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis.Funding
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Spot (tokens mintSpec)

accounts Deposit := book, ballot, owner, pool, receipt, dex, market, source, temp,
  quote, vault, token, insCore, program
accounts Withdraw := book, ballot, owner, pool, receipt, dex, market, dest, quote,
  vault, token, insCore, program
accounts Request := book, ballot, owner, pool, receipt, market, program

@[inline] def ballotPda {n : Nat} (book owner ballot : Fin n) : PdaCheck (Fin n) where
  tag := 0x4c414247
  seed1 := .account book
  seed2 := .account owner
  account := ballot

open Deposit in
@[inline] def depositPda := ballotPda book owner ballot

open Withdraw in
@[inline] def withdrawPda := ballotPda book owner ballot

open Request in
@[inline] def requestPda := ballotPda book owner ballot

-- Sizes and offsets from Insurance/Abi/Insurance. Only an unused receipt
-- lacks a marker, which Insurance sets on a signed first deposit.
@[inline] def poolSpec {ι : Type} (program : ι) (write : Bool) : AccountSpec ι where
  owner := .account program
  writable := write
  minSize := 168
  exactSize := some 168
  tag := some (0, 0x50534e49)

@[inline] def receiptSpec {ι : Type} (program : ι) : AccountSpec ι where
  owner := .account program
  writable := true
  minSize := 128
  exactSize := some 128

structure Position where
  phase : UInt8
  voteEnd : UInt64
  trigger : UInt64
  total : UInt64
  principal : UInt64
  votes : UInt64
  buffer : Bool
  nominal : UInt64
  shares : UInt64
  linked : Bool

@[noinline] def chooseAmount (b : Bool) (x y : UInt64) : UInt64 := if b then x else y

@[inline] def readLeg {n l : Nat} (book ballot pool receipt : Fin n)
    (buffer : Bool) : Query (Fin n) l Bool := do
  if buffer then
    check (← same (Book.q.buffer book) (.account pool)) refused
    same (Ballot.q.bufferReceipt ballot) (.account receipt)
  else
    check (← same (Book.q.insurance book) (.account pool)) refused
    same (Ballot.q.insuranceReceipt ballot) (.account receipt)

@[inline] def position {n l : Nat} (book ballot owner pool receipt program : Fin n) :
    Query (Fin n) l Position := do
  check (← same (Ballot.q.book ballot) (.account book)) refused
  check (← same (Ballot.q.owner ballot) (.account owner)) refused
  check (← same (Book.q.insProgram book) (.account program)) refused
  let kind ← byte pool 5
  check (kind <= 1) refused
  let b := kind == 1
  let bound ← branch b (readLeg book ballot pool receipt true) (readLeg book ballot pool receipt false)
  return ⟨← Book.q.phase book, ← Book.q.voteEnd book, ← Book.q.triggerEnd book, ← Book.q.principal book,
    ← Ballot.q.principal ballot, ← Ballot.q.weight ballot, b,
    chooseAmount b (← Ballot.q.buffer ballot) (← Ballot.q.insurance ballot), ← word receipt 8, bound⟩

structure FundingInput where
  pos : Position
  start : UInt64
  stop : UInt64
  amount : UInt64
  minimum : UInt64
  decimals : UInt8
  fresh : Bool
  key : Pubkey
  insuranceKey : Pubkey
  bufferKey : Pubkey
  insurance : UInt64
  buffer : UInt64

structure Increase where
  total : UInt64
  principal : UInt64
  nominal : UInt64

@[noinline] def compatible (empty sameKey : Bool) : Bool := empty || sameKey

@[inline] def increase (v : FundingInput) (slot : UInt64) : Scalar Increase := do
  Scalar.require (v.pos.phase == 0) refused
  Scalar.require (v.start <= slot) refused
  Scalar.require (slot < v.stop) refused
  Scalar.require (v.pos.votes == 0) refused
  Scalar.require (v.amount > 0) Err.invalidArgument
  Scalar.require (compatible (v.pos.nominal == 0) v.pos.linked) refused
  return ⟨← Scalar.add v.pos.total v.amount, ← Scalar.add v.pos.principal v.amount,
    ← Scalar.add v.pos.nominal v.amount⟩

@[inline] def chooseKey (b : Bool) (x y : Pubkey) : Pubkey :=
  ⟨chooseAmount b x.w0 y.w0, chooseAmount b x.w1 y.w1,
    chooseAmount b x.w2 y.w2, chooseAmount b x.w3 y.w3⟩

open Deposit in
@[inline] def stage : SplTransferCall (Fin count) FundingInput Increase where
  tokProg := token
  src := source
  mint := quote
  dst := temp
  auth := .signer owner
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open Deposit in
@[inline] def depositCall : BoundCpiSpecExt (Fin count) FundingInput Increase :=
  .unsigned (.field book Book.insProgramOff) program 760 72
    (fun v _ _ => .u8 1 <| .u64 v.amount <| .u64 v.minimum .nil)
    (fun v _ _ =>
      .cons pool true false <| .cons receipt true v.fresh <| .cons ballot false true <|
      .cons dex true false <| .cons market true false <| .cons temp true false <|
      .cons quote false false <| .cons vault true false <| .cons token false false <|
      .cons insCore false false .nil)

open Deposit in
/-- Op 27. Stage the owner's quote atoms and deposit all of them into
    Insurance in the same transaction that credits voting principal. -/
@[inline] def depositHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 17 FundingInput Increase where
  targets := DslBranch.vec2 book ballot
  specs := [(book, Book.account {writable := true}), (ballot, Ballot.account {writable := true}),
    (owner, {signer := true}), (pool, poolSpec program true), (receipt, receiptSpec program),
    (quote, mintSpec), (source, tokens quote true), (temp, tokens quote true)]
  distinct := [(book, ballot), (source, temp), (owner, ballot), (temp, vault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 17) Err.invalidInstructionData
    let v ← position book ballot owner pool receipt program
    check (← same (Book.q.quote book) (.account quote)) refused
    Spot.checkMint quote
    Spot.custody temp quote (.account ballot)
    check (← same (.field source 0) (.account quote)) refused
    check (← same (.field source 32) (.account owner)) refused
    let blank := (← tag receipt 0) == 0
    check (compatible (!blank) (← signer receipt)) Err.missingRequiredSignature
    return ⟨v, ← Book.q.start book, ← Book.q.depositEnd book, ← arg 1, ← arg 9,
      ← byte quote 44, blank, ← readKey receipt, ← pubkeyField ballot Ballot.insuranceReceiptOff,
      ← pubkeyField ballot Ballot.bufferReceiptOff, ← Ballot.q.insurance ballot, ← Ballot.q.buffer ballot⟩
  compute := increase
  fields := fun i v _ t => DslBranch.vec2
    (Book.set [.principal t.total])
    (Ballot.set [.principal t.principal,
      .insurance (chooseAmount v.pos.buffer v.insurance t.nominal),
      .buffer (chooseAmount v.pos.buffer t.nominal v.buffer),
      .insuranceReceipt (chooseKey v.pos.buffer v.insuranceKey v.key),
      .bufferReceipt (chooseKey v.pos.buffer v.key v.bufferKey)]) i
  after := fun v slot t p => do
    stage.run v t p
    depositCall.toAfterSigned sig v slot t p
  event := fun v _ t => ⟨27, v.amount, t.nominal, t.principal, t.total⟩

@[noinline] def mayExit (phase : UInt8) (slot voteEnd trigger votes : UInt64) : Bool :=
  if slot < voteEnd then votes == 0 else phase != 0 || slot >= trigger

@[inline] def owned (v : Position) : Scalar Unit := do
  Scalar.require v.linked refused
  Scalar.require (v.nominal > 0) refused
  Scalar.require (v.shares > 0) refused

@[inline] def eligible (v : Position) (slot : UInt64) : Scalar Unit := do
  owned v
  Scalar.require (mayExit v.phase slot v.voteEnd v.trigger v.votes) refused

structure Decrease where
  total : UInt64
  principal : UInt64

/-- Revoke the full nominal balance on either exit. Once voting ends, the
    book retains the denominator at the cutoff, even after settlement. -/
@[inline] def decrease (v : Position) (slot : UInt64) : Scalar Decrease := do
  eligible v slot
  let removed := chooseAmount (slot < v.voteEnd) v.nominal 0
  return ⟨← Scalar.sub v.total removed, ← Scalar.sub v.principal v.nominal⟩

@[inline] def debit (i : Fin 2) (v : Position) (t : Decrease) : Writes :=
  DslBranch.vec2 (Book.set [.principal t.total])
    (Ballot.set [.principal t.principal, .insurance (chooseAmount v.buffer t.principal 0),
      .buffer (chooseAmount v.buffer 0 t.principal)]) i

open Request in
@[inline] def queueSpecs (debits : Bool) : List (Fin count × AccountSpec (Fin count)) :=
  [(book, Book.account {writable := debits}), (ballot, Ballot.account {writable := debits}),
    (owner, {signer := true}), (pool, poolSpec program debits), (receipt, receiptSpec program)]

open Request in
@[inline] def queueRead : Query (Fin count) 1 Position := do
  check ((← ixLen) == 1) Err.invalidInstructionData
  position book ballot owner pool receipt program

open Request in
@[inline] def requestCall : BoundCpiSpecExt (Fin count) Position Unit :=
  .unsigned (.field book Book.insProgramOff) program 328 72
    (fun v _ _ => .u8 4 <| .u64 v.shares .nil)
    (fun _ _ _ => .cons pool false false <| .cons receipt true false <|
      .cons ballot false true <| .cons market false false .nil)

open Request in
/-- Op 36. Queue every share with the original pool's own waiting time. -/
@[inline] def requestHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Position Unit where
  targets := nofun
  specs := queueSpecs false
  errAlias := Err.invalidArgument
  read := queueRead
  compute := eligible
  fields := nofun
  after := requestCall.toAfterSigned sig
  event := fun v _ _ => ⟨36, v.nominal, v.shares, 0, 0⟩

open Request in
@[inline] def cancelCall : BoundCpiSpecExt (Fin count) Position Unit :=
  .unsigned (.field book Book.insProgramOff) program 184 72
    (fun _ _ _ => .u8 5 .nil)
    (fun _ _ _ => .cons receipt true false <| .cons ballot false true .nil)

open Request in
/-- Op 39. Cancel an exit request without changing the principal or vote. -/
@[inline] def cancelHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Position Unit where
  targets := nofun
  specs := queueSpecs false
  errAlias := Err.invalidArgument
  read := queueRead
  compute := fun v _ => owned v
  fields := nofun
  after := cancelCall.toAfterSigned sig
  event := fun v _ _ => ⟨39, v.nominal, v.shares, 0, 0⟩

open Request in
@[inline] def forfeitCall : BoundCpiSpecExt (Fin count) Position Decrease :=
  .unsigned (.field book Book.insProgramOff) program 328 72
    (fun _ _ _ => .u8 6 .nil)
    (fun _ _ _ => .cons pool true false <| .cons receipt true false <|
      .cons ballot false true <| .cons market false false .nil)

open Request in
/-- Op 38. Only Insurance can establish that all shares are worthless. -/
@[inline] def forfeitHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 1 Position Decrease where
  targets := DslBranch.vec2 book ballot
  specs := queueSpecs true
  distinct := [(book, ballot)]
  errAlias := Err.invalidArgument
  read := queueRead
  compute := decrease
  fields := fun i v _ t => debit i v t
  after := forfeitCall.toAfterSigned sig
  event := fun v _ t => ⟨38, v.nominal, t.principal, t.total, 0⟩

structure Redemption where
  pos : Position
  minimum : UInt64

@[noinline] def withdrawOp (buffer : Bool) : UInt8 := if buffer then 8 else 2

open Withdraw in
@[inline] def withdrawCall : BoundCpiSpecExt (Fin count) Redemption Decrease :=
  .unsigned (.field book Book.insProgramOff) program 760 72
    (fun v _ _ => .u8 (withdrawOp v.pos.buffer) <| .u64 v.pos.shares <| .u64 v.minimum .nil)
    (fun _ _ _ =>
      .cons pool true false <| .cons receipt true false <| .cons ballot false true <|
      .cons dex false false <| .cons market true false <| .cons dest true false <|
      .cons quote false false <| .cons vault true false <| .cons token false false <|
      .cons insCore false false .nil)

open Withdraw in
/-- Op 37. The signed owner supplies a minimum quote payout, never a share
    count. The market pays directly into that owner's quote wallet. -/
@[inline] def withdrawHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 2 (Fin count) 9 Redemption Decrease where
  targets := DslBranch.vec2 book ballot
  specs := [(book, Book.account {writable := true}), (ballot, Ballot.account {writable := true}),
    (owner, {signer := true}), (pool, poolSpec program true), (receipt, receiptSpec program),
    (quote, mintSpec), (dest, tokens quote true)]
  distinct := [(book, ballot), (owner, ballot), (dest, vault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 9) Err.invalidInstructionData
    let v ← position book ballot owner pool receipt program
    check (← same (Book.q.quote book) (.account quote)) refused
    check (← same (.field dest 0) (.account quote)) refused
    check (← same (.field dest 32) (.account owner)) refused
    return ⟨v, ← arg 1⟩
  compute := fun v slot => decrease v.pos slot
  fields := fun i v _ t => debit i v.pos t
  after := withdrawCall.toAfterSigned sig
  event := fun v _ t => ⟨37, v.pos.nominal, t.principal, t.total, v.minimum⟩

end Percolator.Futarchy.Genesis.Funding
