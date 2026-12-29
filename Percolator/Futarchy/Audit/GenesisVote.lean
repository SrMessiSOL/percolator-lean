import Percolator.Futarchy.Impl.GenesisVote

/-! Allocation and voting promises on the executable Genesis handlers.
    Amounts and doubled majority thresholds are compared as natural numbers. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify
open Percolator.Futarchy.Genesis
open Percolator.GovernanceModule (GovRealm realmSpec)

open Propose in
/-- The plan fixes both reserve floors in quote atoms and names the LP's
    quote vault before any participant can vote for it. The realm bound
    to the book supplies the voting period for the proposed schedule. -/
def GenesisPlanBinding : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Terms),
  (planHandler slot).read.eval a = .ok v →
    UInt64.ofNat a.ix.size = 105 ∧ v.book = a.key book ∧ v.author = a.key author ∧
    v.insuranceFloor = byteArrayReadU64 a.ix 89 ∧ v.bufferFloor = byteArrayReadU64 a.ix 97 ∧
    v.quoteVault = a.key quoteVault ∧ (realm, realmSpec) ∈ (planHandler slot).specs ∧
    (Book.readBytes (a.acct book).data).dao = a.key realm ∧
    v.votingPeriod = (GovRealm.readBytes (a.acct realm).data).votingPeriodSlots ∧
    v.epoch = byteArrayReadU64 a.ix 49 ∧ v.delay = byteArrayReadU64 a.ix 57

/-- A full veto fits between the two reserved epochs. Computing the
    application span in Incentives cannot overflow either operation. -/
def GenesisVetoWindow : Prop := ∀ (v : Terms) (slot : UInt64),
  ((planHandler slot).compute v slot).eval = .ok () →
    2 ≤ v.epoch.toNat ∧ 2 ≤ v.delay.toNat ∧ 0 < v.votingPeriod.toNat ∧
    v.votingPeriod.toNat ≤ (v.delay.toNat - 2) * v.epoch.toNat ∧
    v.delay.toNat + 2 < 2^64 ∧ (v.delay.toNat + 2) * v.epoch.toNat < 2^64

/-- Even if the change is applied in the last slot of an epoch, a veto
    started then can finish with a full epoch to spare before activation. -/
def GenesisVetoMargin : Prop := ∀ (v : Terms) (slot : UInt64) (elapsed : Nat),
  ((planHandler slot).compute v slot).eval = .ok () → elapsed < v.epoch.toNat →
    elapsed + v.votingPeriod.toNat + v.epoch.toNat < v.delay.toNat * v.epoch.toNat

/-- New plans start empty. Every positive support balance therefore belongs
    to a complete, immutable allocation, including its incentive terms. -/
def GenesisPlan : Prop := ∀ (v : Terms) (slot : UInt64),
  let h := planHandler slot
  h.targets 0 = Propose.plan ∧
  h.fields 0 v slot () = Plan.set [.header, .book v.book, .author v.author, .allocated 0,
    .support 0, .lpCoin 0, .entries 0, .stakeBps v.stake, .feeBps v.fee, .quoteTarget v.target,
    .initialReward v.initial, .ramp v.ramp, .terminal v.terminal, .epochSlots v.epoch,
    .delayEpochs v.delay, .maxTargets v.maxTargets, .insuranceWeight v.ins, .bufferWeight v.buf,
    .insuranceFloor v.insuranceFloor, .bufferFloor v.bufferFloor, .quoteVault v.quoteVault]

open Percolator.Futarchy.Genesis.Append in
def GenesisAppendBinding : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Row),
  let b := Book.readBytes (a.acct book).data
  let p := Plan.readBytes (a.acct plan).data
  (appendHandler slot).read.eval a = .ok v →
    b.phase = 0 ∧ p.book = a.key book ∧ p.author = a.key author ∧
    v.plan = a.key plan ∧ v.recipient = a.key recipient ∧
    (v.lp = 1 ↔ b.lpVault = v.recipient) ∧
    v.supply = b.supply ∧ v.assigned = p.allocated ∧ v.priorLP = p.lpCoin ∧ v.endSlot = b.voteEnd

def GenesisSigners : Prop := ∀ (slot : UInt64) (back : Bool),
  (Propose.author, {signer := true}) ∈ (planHandler slot).specs ∧
  (Genesis.Append.author, {signer := true}) ∈ (appendHandler slot).specs ∧
  (Cast.owner, {signer := true}) ∈ (voteHandler back slot).specs

/-- Every append consumes a positive part of the remaining allocation.
    A complete plan can never be extended. Only one LP entry is possible. -/
def GenesisAppend : Prop := ∀ (slot : UInt64) (v : Row) (total : UInt64),
  ((appendHandler slot).compute v slot).eval = .ok total →
    slot < v.endSlot ∧ 0 < v.amount ∧ v.assigned < v.supply ∧
    total.toNat = v.assigned.toNat + v.amount.toNat ∧ total ≤ v.supply ∧
    (v.lp = 1 → v.priorLP = 0)

open Percolator.Futarchy.Genesis.Append in
def GenesisEntry : Prop := ∀ (slot : UInt64) (v : Row) (total : UInt64),
  let h := appendHandler slot
  h.targets 0 = plan ∧ h.targets 1 = entry ∧
    h.fields 0 v slot total = Plan.set [.allocated total, .entries (v.count + 1),
      .lpCoin (if v.lp == 1 then v.amount else v.priorLP)] ∧
    h.fields 1 v slot total = Entry.init
      { lp := v.lp, claimed := 0, reserved := 0, amount := v.amount,
        plan := v.plan, recipient := v.recipient }

/-- Running allocated balance and row amounts, starting from an empty plan. -/
inductive GenesisRows (supply : UInt64) : UInt64 → List UInt64 → Prop
  | empty : GenesisRows supply 0 []
  | append {slot total : UInt64} {v : Row} {rows : List UInt64} :
      GenesisRows supply v.assigned rows → v.supply = supply →
      ((appendHandler slot).compute v slot).eval = .ok total →
      GenesisRows supply total (v.amount :: rows)

def GenesisAllocation : Prop := ∀ (v : Outcome) (slot : UInt64) (rows : List UInt64),
  GenesisRows v.supply v.allocated rows →
  ((sealHandler slot).compute v slot).eval = .ok () →
    (rows.map UInt64.toNat).sum = v.supply.toNat

open Cast in
/-- Voting requires a fully allocated plan, a positive LP allocation and
    the correct owner. A live vote cannot be moved without retracting it. -/
def GenesisVoteBinding : Prop := ∀ (back : Bool) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Vote),
  let b := Book.readBytes (a.acct book).data
  let p := Plan.readBytes (a.acct plan).data
  let t := Ballot.readBytes (a.acct ballot).data
  (voteHandler back slot).read.eval a = .ok v →
    b.phase = 0 ∧ p.book = a.key book ∧ t.book = a.key book ∧ t.owner = a.key owner ∧
    p.allocated = b.supply ∧ 0 < p.lpCoin ∧ (t.weight ≠ 0 → t.choice = a.key plan) ∧
    v.principal = t.principal ∧ v.old = t.weight ∧ v.voted = b.voted ∧
    v.support = p.support ∧ v.endSlot = b.voteEnd ∧ v.plan = a.key plan

/-- The old vote is removed from both counters before adding the full
    deposited principal or zero. Neither counter can wrap. -/
def GenesisVoteConservation : Prop := ∀ (back : Bool) (slot : UInt64) (v : Vote) (t : Tally),
  ((voteHandler back slot).compute v slot).eval = .ok t →
    slot < v.endSlot ∧ 0 < (if back then v.principal else v.old) ∧
    t.weight = (if back then v.principal else 0) ∧
    t.voted.toNat + v.old.toNat = v.voted.toNat + t.weight.toNat ∧
    t.support.toNat + v.old.toNat = v.support.toNat + t.weight.toNat

/-- Both new votes and retractions freeze at the same slot. -/
def GenesisFrozen : Prop := ∀ (back : Bool) (slot : UInt64) (v : Vote) (t : Tally),
  v.endSlot ≤ slot → ((voteHandler back slot).compute v slot).eval ≠ .ok t

def GenesisRefresh : Prop := ∀ (slot : UInt64) (v : Vote) (t : Tally),
  v.old = v.principal → ((voteHandler true slot).compute v slot).eval = .ok t →
    t.voted = v.voted ∧ t.support = v.support ∧ t.weight = v.old

open Cast in
def GenesisVoteWrites : Prop := ∀ (back : Bool) (slot : UInt64) (v : Vote) (t : Tally),
  let h := voteHandler back slot
  h.targets 0 = book ∧ h.targets 1 = plan ∧ h.targets 2 = ballot ∧
    h.fields 0 v slot t = Book.set [.voted t.voted] ∧
    h.fields 1 v slot t = Plan.set [.support t.support] ∧
    h.fields 2 v slot t = Ballot.set [.weight t.weight, .choice v.plan]

open Seal in
def GenesisSealBinding : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Outcome),
  let b := Book.readBytes (a.acct book).data
  let p := Plan.readBytes (a.acct plan).data
  (sealHandler slot).read.eval a = .ok v →
    b.phase = 0 ∧ p.book = a.key book ∧
    v = ⟨b.principal, b.voted, p.support, b.supply, p.allocated, p.lpCoin,
      b.voteEnd, b.triggerEnd, b.claimSlots, a.key plan, b.bump⟩

/-- Strictly more than half of eligible deposits must vote, and strictly
    more than half of the votes cast must support this exact plan. -/
def GenesisMajorities : Prop := ∀ (v : Outcome) (slot : UInt64),
  ((sealHandler slot).compute v slot).eval = .ok () ↔
    v.start ≤ slot ∧ slot < v.stop ∧ v.allocated = v.supply ∧ 0 < v.lp ∧
    v.voted ≤ v.principal ∧ v.support ≤ v.voted ∧
    v.principal.toNat < 2 * v.voted.toNat ∧ v.voted.toNat < 2 * v.support.toNat

open Seal in
/-- Sealing fixes the winner and the exclusive payout deadline.
    The deadline saturates at the last representable slot. -/
def GenesisDeadline : Prop := ∀ (v : Outcome) (slot : UInt64),
  let h := sealHandler slot
  let d := deadlineAt slot v.duration
  h.targets 0 = book ∧
    h.fields 0 v slot () = Book.set [.header v.bump 1 0, .winner v.plan, .deadline d] ∧
    d.toNat = min (slot.toNat + v.duration.toNat) (2^64 - 1)

def GenesisVoteBounds : Prop := ∀ (back : Bool) (slot : UInt64),
  (planHandler slot).toUpdateN.Bounded ∧ (planHandler slot).toUpdateN.Safe ∧
  (appendHandler slot).toUpdateN.Bounded ∧ (appendHandler slot).toUpdateN.Safe ∧
  (voteHandler back slot).toUpdateN.Bounded ∧ (voteHandler back slot).toUpdateN.Safe ∧
  (sealHandler slot).toUpdateN.Bounded ∧ (sealHandler slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
