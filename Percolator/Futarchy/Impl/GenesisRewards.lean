import Percolator.Futarchy.Impl.GenesisFunding

/-! The ballot owns the Insurance receipts. Its PDA signs only the three
    specified calls to the elected distributor on behalf of the voter.
    Incentives scores the receipts and mints the resulting COIN. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis.Rewards
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open Percolator.Incentives (IncentiveConfig IncentiveTarget ReceiptCheckpoint EpochPool)

accounts Open := book, ballot, owner, cfg, target, receipt, checkpoint, inc, system
accounts Submit := book, ballot, owner, cfg, target, receipt, checkpoint, inc, pool
accounts Claim := book, ballot, owner, cfg, target, receipt, checkpoint, inc, pool, mint, dest, auth, token

open Open in
@[inline] def openPda := Funding.ballotPda book owner ballot

open Submit in
@[inline] def submitPda := Funding.ballotPda book owner ballot

open Claim in
@[inline] def claimPda := Funding.ballotPda book owner ballot

@[inline] def linked {n l : Nat} (book ballot owner cfg target receipt inc : Fin n) :
    Query (Fin n) l Unit := do
  check (← same (Ballot.q.book ballot) (.account book)) refused
  check (← same (Ballot.q.owner ballot) (.account owner)) refused
  check (← same (Book.q.incProgram book) (.account inc)) refused
  check (← same (Book.q.distributor book) (.account cfg)) refused
  check (← same (IncentiveTarget.q.cfg target) (.account cfg)) refused
  check (← same (IncentiveTarget.q.receiptProgram target) (Book.q.insProgram book)) refused
  let ins ← same (Ballot.q.insuranceReceipt ballot) (.account receipt)
  let buf ← same (Ballot.q.bufferReceipt ballot) (.account receipt)
  let a ← same (IncentiveTarget.q.targetKey target) (Book.q.insurance book)
  let b ← same (IncentiveTarget.q.targetKey target) (Book.q.buffer book)
  check ((ins && a) || (buf && b)) refused

@[inline] def recorded {n l : Nat} (cfg ballot target receipt checkpoint : Fin n) :
    Query (Fin n) l Unit := do
  check (← same (ReceiptCheckpoint.q.cfg checkpoint) (.account cfg)) refused
  check (← same (ReceiptCheckpoint.q.owner checkpoint) (.account ballot)) refused
  check (← same (ReceiptCheckpoint.q.target checkpoint) (.account target)) refused
  check (← same (ReceiptCheckpoint.q.receiptKey checkpoint) (.account receipt)) refused

open Open in
@[inline] def openCall : BoundCpiSpecExt (Fin count) Unit Unit :=
  .unsigned (.field book Book.incProgramOff) inc 472 8
    (fun _ _ _ => .u8 13 .nil)
    (fun _ _ _ => .cons cfg false false <| .cons target false false <| .cons checkpoint true false <|
      .cons receipt false false <| .cons ballot true true <| .cons system false false .nil)

open Open in
/-- Op 42. Fund the canonical INCK address with rent for 160 bytes in the
    same transaction. The ballot signs as the payer without spending its rent. -/
@[inline] def openHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Unit Unit where
  targets := nofun
  specs := [(owner, {signer := true}), (book, Book.account {}), (ballot, Ballot.account {writable := true}),
    (cfg, {IncentiveConfig.account (ι := Fin count) {} with owner := .account inc}),
    (target, {IncentiveTarget.account (ι := Fin count) {} with owner := .account inc}),
    (checkpoint, {writable := true})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    linked book ballot owner cfg target receipt inc
  compute := fun _ _ => pure ()
  fields := nofun
  after := openCall.toAfterSigned sig
  event := fun _ slot _ => ⟨42, slot, 0, 0, 0⟩

open Submit in
@[inline] def submitCall : BoundCpiSpecExt (Fin count) UInt8 Unit :=
  .unsigned (.field book Book.incProgramOff) inc 472 8
    (fun flag _ _ => .u8 2 <| .u8 flag .nil)
    (fun _ _ _ => .cons cfg false false <| .cons target false false <| .cons pool true false <|
      .cons checkpoint true false <| .cons receipt false false <| .cons ballot false true .nil)

open Submit in
/-- Op 43. Only the signer can explicitly relinquish a previous epoch. -/
@[inline] def submitHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 2 UInt8 Unit where
  targets := nofun
  specs := [(owner, {signer := true}), (book, Book.account {}), (ballot, Ballot.account {}),
    (cfg, {IncentiveConfig.account (ι := Fin count) {} with owner := .account inc}),
    (target, {IncentiveTarget.account (ι := Fin count) {} with owner := .account inc}),
    (checkpoint, {ReceiptCheckpoint.account (ι := Fin count) {writable := true} with owner := .account inc}),
    (pool, {EpochPool.account (ι := Fin count) {writable := true} with owner := .account inc})]
  distinct := [(pool, checkpoint)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 2) Err.invalidInstructionData
    linked book ballot owner cfg target receipt inc
    recorded cfg ballot target receipt checkpoint
    argByteAt 1
  compute := fun flag _ => Scalar.require (flag <= 1) Err.invalidArgument
  fields := nofun
  after := submitCall.toAfterSigned sig
  event := fun flag slot _ => ⟨43, slot, flag.toUInt64, 0, 0⟩

open Claim in
@[inline] def claimCall : BoundCpiSpecExt (Fin count) Unit Unit :=
  .unsigned (.field book Book.incProgramOff) inc 616 8
    (fun _ _ _ => .u8 3 .nil)
    (fun _ _ _ => .cons cfg false false <| .cons pool true false <| .cons checkpoint true false <|
      .cons ballot false true <| .cons mint true false <| .cons dest true false <|
      .cons auth false false <| .cons token false false .nil)

open Claim in
/-- Op 44. Preserve the claim on an already scored receipt after an exit.
    Incentives checks the epoch pool and its mint authority before minting. -/
@[inline] def claimHandler (sig : PdaSigner (Fin count)) (_ : UInt64) :
    Handler 0 (Fin count) 1 Unit Unit where
  targets := nofun
  specs := [(owner, {signer := true}), (book, Book.account {}), (ballot, Ballot.account {}),
    (cfg, {IncentiveConfig.account (ι := Fin count) {} with owner := .account inc}),
    (target, {IncentiveTarget.account (ι := Fin count) {} with owner := .account inc}),
    (checkpoint, {ReceiptCheckpoint.account (ι := Fin count) {writable := true} with owner := .account inc}),
    (pool, {EpochPool.account (ι := Fin count) {writable := true} with owner := .account inc}),
    (mint, {Spot.mintSpec (ι := Fin count) with writable := true}), (dest, Spot.tokens mint true)]
  distinct := [(pool, checkpoint), (mint, dest)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    linked book ballot owner cfg target receipt inc
    recorded cfg ballot target receipt checkpoint
    check (← same (Book.q.mint book) (.account mint)) refused
    check (← same (Book.q.mintAuthority book) (.account auth)) refused
    Spot.checkMint mint
    check (← same (.field dest 0) (.account mint)) refused
    check (← same (.field dest 32) (.account owner)) refused
  compute := fun _ _ => pure ()
  fields := nofun
  after := claimCall.toAfterSigned sig
  event := fun _ slot _ => ⟨44, slot, 0, 0, 0⟩

end Percolator.Futarchy.Genesis.Rewards
