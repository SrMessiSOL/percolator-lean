import Percolator.Futarchy.Impl.GenesisBook
import Percolator.Governance.Impl.Lock
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslArith

/-! A plan contains positive, exact allocations. Each signed append adds
    a new recipient. Reaching the supply freezes the plan automatically. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslArith
open Percolator.GovernanceModule (GovRealm realmSpec)

accounts Propose := book, plan, author, quoteVault, realm
structure Terms where
  start : UInt64
  endSlot : UInt64
  book : Pubkey
  author : Pubkey
  stake : UInt64
  fee : UInt64
  target : UInt64
  initial : UInt64
  ramp : UInt64
  terminal : UInt64
  epoch : UInt64
  delay : UInt64
  maxTargets : UInt64
  ins : UInt64
  buf : UInt64
  insuranceFloor : UInt64
  bufferFloor : UInt64
  quoteVault : Pubkey
  votingPeriod : UInt64

/-- Activation counts epochs from the current epoch's start. Reserve the
    partial epoch and a full epoch after voting. The longer application
    window computed by Incentives must also fit in a slot count. -/
@[inline] def vetoWindow (period epoch delay : UInt64) : Scalar Unit := do
  Scalar.require (2 <= epoch) refused
  Scalar.require (0 < period) refused
  let votingEpochs ← checkedSub delay 2
  let votingSlots ← mulDivFloor votingEpochs epoch 1
  Scalar.require (period <= votingSlots) refused
  let applicationEpochs ← checkedAdd delay 2
  let _ ← mulDivFloor applicationEpochs epoch 1
  pure ()

@[inline] def policy (v : Terms) (slot : UInt64) : Scalar Unit := do
  vetoWindow v.votingPeriod v.epoch v.delay
  Scalar.require (v.start <= slot && slot < v.endSlot) refused
  Scalar.require (0 < v.stake && v.stake <= 10000) refused
  Scalar.require (v.fee <= 10000) refused
  Scalar.require (0 < v.target) refused
  Scalar.require (0 < v.initial && v.initial <= v.terminal) refused
  Scalar.require (2 <= v.maxTargets && v.maxTargets <= 1024) refused
  let total ← checkedAdd v.ins v.buf
  Scalar.require (total <= 10000) refused
  let i ← bpsFloor v.initial v.ins
  let b ← bpsFloor v.initial v.buf
  Scalar.require (0 < i && 0 < b) refused

open Propose in
@[inline] def planHandler (_ : UInt64) : Handler 1 (Fin count) 105 Terms Unit where
  targets := fun _ => plan
  specs := [(book, Book.account {}), (plan, fresh Plan.size), (author, {signer := true}),
    (realm, realmSpec)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 105) Err.invalidInstructionData
    check ((← Book.q.phase book) == 0) refused
    check (← same (Book.q.dao book) (.account realm)) refused
    return ⟨← Book.q.start book, ← Book.q.voteEnd book, ← readKey book, ← readKey author,
      ← arg 1, ← arg 9, ← arg 17, ← arg 25, ← arg 33, ← arg 41, ← arg 49, ← arg 57, ← arg 65,
      ← arg 73, ← arg 81, ← arg 89, ← arg 97, ← readKey quoteVault,
      ← word realm GovRealm.votingPeriodSlotsOff⟩
  compute := policy
  fields := fun _ a _ _ => Plan.set [.header, .book a.book, .author a.author, .allocated 0,
    .support 0, .lpCoin 0, .entries 0, .stakeBps a.stake, .feeBps a.fee, .quoteTarget a.target,
    .initialReward a.initial, .ramp a.ramp, .terminal a.terminal, .epochSlots a.epoch,
    .delayEpochs a.delay, .maxTargets a.maxTargets, .insuranceWeight a.ins, .bufferWeight a.buf,
    .insuranceFloor a.insuranceFloor, .bufferFloor a.bufferFloor, .quoteVault a.quoteVault]
  event := fun a _ _ => ⟨24, a.stake, a.fee, a.target, a.epoch⟩

accounts Append := book, plan, author, entry, recipient
structure Row where
  plan : Pubkey
  recipient : Pubkey
  supply : UInt64
  assigned : UInt64
  count : UInt64
  amount : UInt64
  lp : UInt8
  priorLP : UInt64
  endSlot : UInt64

@[inline] def extendPlan (a : Row) (slot : UInt64) : Scalar UInt64 := do
  Scalar.require (slot < a.endSlot) refused
  Scalar.require (a.count < 10000) refused
  Scalar.require (0 < a.amount) refused
  Scalar.require (a.lp <= 1) refused
  if a.lp == 1 then Scalar.require (a.priorLP == 0) refused
  let total ← checkedAdd a.assigned a.amount
  Scalar.require (total <= a.supply) refused
  return total

open Percolator.Futarchy.Genesis.Append in
@[inline] def appendHandler (_ : UInt64) : Handler 2 (Fin count) 10 Row UInt64 where
  targets := DslBranch.vec2 plan entry
  specs := [(book, Book.account {}), (plan, Plan.account {writable := true}),
    (author, {signer := true}), (entry, fresh Entry.size)]
  distinct := [(plan, entry)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 10) Err.invalidInstructionData
    check ((← Book.q.phase book) == 0) refused
    check (← same (Plan.q.book plan) (.account book)) refused
    check (← same (Plan.q.author plan) (.account author)) refused
    let lp ← argByteAt 1
    check ((lp == 1) == (← same (Book.q.lpVault book) (.account recipient))) refused
    return ⟨← readKey plan, ← readKey recipient, ← Book.q.supply book, ← Plan.q.allocated plan,
      ← Plan.q.entries plan, ← arg 2, lp, ← Plan.q.lpCoin plan, ← Book.q.voteEnd book⟩
  compute := extendPlan
  fields := fun i a _ total => DslBranch.vec2
    (Plan.set [.allocated total, .entries (a.count + 1), .lpCoin (if a.lp == 1 then a.amount else a.priorLP)])
    (Entry.init { lp := a.lp, claimed := 0, reserved := 0, amount := a.amount, plan := a.plan, recipient := a.recipient }) i
  event := fun a _ t => ⟨25, a.amount, t, a.supply, a.lp.toUInt64⟩

accounts Cast := book, plan, ballot, owner
structure Vote where
  principal : UInt64
  old : UInt64
  voted : UInt64
  support : UInt64
  endSlot : UInt64
  plan : Pubkey

structure Tally where
  voted : UInt64
  support : UInt64
  weight : UInt64

/-- Refresh replaces the whole previous vote. Switching plans requires a retraction. -/
@[inline] def tally (back : Bool) (v : Vote) (slot : UInt64) : Scalar Tally := do
  if back then
    Scalar.require (slot < v.endSlot && 0 < v.principal) refused
  else
    Scalar.require (slot < v.endSlot && 0 < v.old) refused
  let weight := if back then v.principal else 0
  let voted ← checkedSub v.voted v.old
  let support ← checkedSub v.support v.old
  return ⟨← checkedAdd voted weight, ← checkedAdd support weight, weight⟩

@[inline] def three {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

open Cast in
@[inline] def voteHandler (back : Bool) (_ : UInt64) : Handler 3 (Fin count) 1 Vote Tally where
  targets := three book plan ballot
  specs := [(book, Book.account {writable := true}), (plan, Plan.account {writable := true}),
    (ballot, Ballot.account {writable := true}), (owner, {signer := true})]
  distinct := [(book, plan), (book, ballot), (plan, ballot)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Book.q.phase book) == 0) refused
    check (← same (Plan.q.book plan) (.account book)) refused
    check (← same (Ballot.q.book ballot) (.account book)) refused
    check (← same (Ballot.q.owner ballot) (.account owner)) refused
    check ((← Plan.q.allocated plan) == (← Book.q.supply book)) refused
    check (0 < (← Plan.q.lpCoin plan)) refused
    let old ← Ballot.q.weight ballot
    let samePlan ← same (Ballot.q.choice ballot) (.account plan)
    check ((old == 0) || samePlan) refused
    return ⟨← Ballot.q.principal ballot, old, ← Book.q.voted book, ← Plan.q.support plan,
      ← Book.q.voteEnd book, ← readKey plan⟩
  compute := tally back
  fields := fun i a _ b => three (Book.set [.voted b.voted])
    (Plan.set [.support b.support]) (Ballot.set [.weight b.weight, .choice a.plan]) i
  event := fun _ _ t => ⟨if back then 28 else 29, t.weight, t.voted, t.support, 0⟩

accounts Seal := book, plan
structure Outcome where
  principal : UInt64
  voted : UInt64
  support : UInt64
  supply : UInt64
  allocated : UInt64
  lp : UInt64
  start : UInt64
  stop : UInt64
  duration : UInt64
  plan : Pubkey
  bump : UInt8

@[noinline] def deadlineAt (slot duration : UInt64) : UInt64 :=
  let d := slot + duration
  if d < slot then 18446744073709551615 else d

/-- The two denominators differ. Halve first so that doubling cannot wrap. -/
@[inline] def qualify (a : Outcome) (slot : UInt64) : Scalar Unit := do
  Scalar.require (a.start <= slot && slot < a.stop) refused
  Scalar.require (a.allocated == a.supply && 0 < a.lp) refused
  Scalar.require (a.voted <= a.principal && a.support <= a.voted) refused
  Scalar.require (a.principal / 2 < a.voted) refused
  Scalar.require (a.voted / 2 < a.support) refused

open Seal in
@[inline] def sealHandler (_ : UInt64) : Handler 1 (Fin count) 1 Outcome Unit where
  targets := fun _ => book
  specs := [(book, Book.account {writable := true}), (plan, Plan.account {})]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Book.q.phase book) == 0) refused
    check (← same (Plan.q.book plan) (.account book)) refused
    return ⟨← Book.q.principal book, ← Book.q.voted book, ← Plan.q.support plan,
      ← Book.q.supply book, ← Plan.q.allocated plan, ← Plan.q.lpCoin plan,
      ← Book.q.voteEnd book, ← Book.q.triggerEnd book, ← Book.q.claimSlots book, ← readKey plan,
      ← Book.q.bump book⟩
  compute := qualify
  fields := fun _ v slot _ => Book.set [.header v.bump 1 0, .winner v.plan,
    .deadline (deadlineAt slot v.duration)]
  event := fun v slot _ => ⟨30, v.voted, v.support, v.supply, deadlineAt slot v.duration⟩

end Percolator.Futarchy.Genesis
