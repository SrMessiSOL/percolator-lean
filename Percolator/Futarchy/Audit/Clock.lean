import Percolator.Futarchy.Impl.Observe

/-! Who can initialize a clock, what earns weight, and which values reach
    the settlement record. All times refer to slots. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify Percolator.Futarchy.Timed
open Percolator.Incentives (GovProposal)
open Percolator.Futarchy.Spot (Pool)

open Configure in
/-- Only the recorded DAO can set the interval, delay, seed price and cap.
    A successful configuration replaces a zero interval with a positive one. -/
def ClockConfiguration : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Settings),
  let h := configureHandler slot
  let s := Pool.readBytes (a.acct pool).data
  h.read.eval a = .ok v →
    (dao, {signer := true}) ∈ h.specs ∧ s.dao = a.key dao ∧
    byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 0 ∧ s.interval = 0 ∧ 0 < v.interval ∧
    (v.cap.lo ≠ 0 ∨ v.cap.hi ≠ 0) ∧
    h.targets 0 = pool ∧ h.fields 0 v slot () = Pool.set [.interval v.interval, .delaySlots v.delay,
      .initialLo v.initial.lo, .initialHi v.initial.hi, .capLo v.cap.lo, .capHi v.cap.hi]

open Issue in
/-- Only an open proposal in the DAO's realm can establish a decision.
    The proposal determines the number and deadline. -/
def ClockMandate : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Mandate),
  let s := Pool.readBytes (a.acct pool).data
  let g := GovProposal.readBytes (a.acct proposal).data
  let h := issueHandler slot
  h.read.eval a = .ok v → (h.compute v slot).eval = .ok () →
    UInt64.ofNat a.ix.size = 1 ∧ 0 < s.interval ∧ g.passed = 0 ∧ g.pad = 0 ∧
    g.actionKind ≤ 3 ∧ g.realm = s.dao ∧ slot < g.votingEndSlot ∧
    v = ⟨a.key proposal, g.realm, a.key pool, g.proposalId, g.votingEndSlot⟩

open Issue in
/-- The decision address is tied to one proposal. No prices or outcome
    enter the account at creation. -/
def ClockCreation : Prop := ∀ (v : Mandate) (slot : UInt64) (bump : UInt8),
  createDecision.address = { tag := 0x43454446, seed1 := .account proposal, account := decision } ∧
  createDecision.size = Decision.size ∧
  createDecision.contents v slot () bump = Decision.init
    { outcome := 0, liquidityGap := 0, reserved := 0, proposal := v.key, realm := v.realm
      proposalId := v.number, endSlot := v.deadline, passLow := 0, failLow := 0
      coveredThrough := 0, passHigh := 0, failHigh := 0, pool := v.liquidity, lockedCoin := 0 }

open LP.Launch in
/-- The decision must select this pool. Launch inherits the exact LP
    eligibility checks, commits the common seed and resets all three sums. -/
def ClockLaunch : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count))
    (v : Starting) (pair : LP.Leg × LP.Leg),
  let s := Pool.readBytes (a.acct pool).data
  let d := Decision.readBytes (a.acct decision).data
  let h := startHandler slot
  let lp := LP.launchHandler slot
  h.read.eval a = .ok v → (h.compute v slot).eval = .ok pair →
    lp.read.eval a = .ok v.opening ∧ (lp.compute v.opening slot).eval = .ok pair ∧
    d.pool = a.key pool ∧ d.coveredThrough = 0 ∧
    v.delay = s.delaySlots ∧ v.interval = s.interval ∧ 0 < v.interval ∧
    v.initial = ⟨s.initialLo, s.initialHi⟩ ∧
    slot.toNat + v.delay.toNat < v.opening.deadline.toNat ∧
    slot.toNat + v.interval.toNat < v.opening.deadline.toNat ∧
    h.targets 0 = pool ∧ h.fields 0 v slot pair = Pool.set [
      .startSlot (slot + v.delay), .lastSlot slot,
      .pObsLo v.initial.lo, .pObsHi v.initial.hi, .pSumLo 0, .pSumHi 0,
      .fObsLo v.initial.lo, .fObsHi v.initial.hi, .fSumLo 0, .fSumHi 0,
      .sObsLo v.initial.lo, .sObsHi v.initial.hi, .sSumLo 0, .sSumHi 0] (lp.fields 0 v.opening slot pair)

open Observe in
/-- No user-supplied prices or timestamps. Both handlers read an active,
    unsealed, mutually bound pool and decision. -/
def ClockWindow : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (w : Window),
  let s := Pool.readBytes (a.acct pool).data
  let d := Decision.readBytes (a.acct decision).data
  (sealHandler slot).read.eval a = .ok w →
    UInt64.ofNat a.ix.size = 1 ∧ byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 1 ∧
    s.decision = a.key decision ∧ d.pool = a.key pool ∧ d.outcome = 0 ∧ d.coveredThrough = 0 ∧
    w = ⟨s.startSlot, s.lastSlot, d.endSlot,
      ⟨⟨s.pObsLo, s.pObsHi⟩, ⟨s.pSumLo, s.pSumHi⟩⟩, ⟨⟨s.fObsLo, s.fObsHi⟩, ⟨s.fSumLo, s.fSumHi⟩⟩⟩

open Observe in
def ClockReserves : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Sample),
  let s := Pool.readBytes (a.acct pool).data
  (sampleHandler slot).read.eval a = .ok v →
    (sealHandler slot).read.eval a = .ok v.clock ∧
    v = ⟨v.clock, s.interval, ⟨s.capLo, s.capHi⟩,
      ⟨⟨s.sObsLo, s.sObsHi⟩, ⟨s.sSumLo, s.sSumHi⟩⟩,
      s.base, s.quote, s.passBase, s.passQuote, s.failBase, s.failQuote⟩

/-- The delay has zero weight. A sample cannot count the same slot twice. -/
def ClockWeight : Prop := ∀ (w : Window) (slot : UInt64),
  (weight w slot).toNat = slot.toNat - max w.start.toNat w.last.toNat

/-- No samples at or after expiry. Either all three observations
    advance with identical elapsed weight, or all three remain unchanged. -/
def ClockSample : Prop := ∀ (slot : UInt64) (v : Sample) (n : Next),
  let w := v.clock
  let e := weight w slot
  ((sampleHandler slot).compute v slot).eval = .ok n ↔
    w.last ≤ slot ∧ slot < w.deadline ∧ 0 < v.interval ∧
    (0 < v.base ∧ 0 < v.quote) ∧ (0 < v.pBase ∧ 0 < v.pQuote) ∧ (0 < v.fBase ∧ 0 < v.fQuote) ∧
    n = if v.interval ≤ slot - w.last then
      ⟨slot, tick w.pass v.cap v.pBase v.pQuote e, tick w.fail v.cap v.fBase v.fQuote e,
        tick v.spot v.cap v.base v.quote e⟩ else ⟨w.last, w.pass, w.fail, v.spot⟩

/-- Each price has exactly the same cutoff and denominator. -/
def ClockSeal : Prop := ∀ (slot : UInt64) (w : Window) (t : Wide × Wide),
  let e := weight w w.deadline
  let duration := w.deadline - w.start
  ((sealHandler slot).compute w slot).eval = .ok t ↔
    w.deadline ≤ slot ∧ w.last < w.deadline ∧ w.start < w.deadline ∧
    t = (twap w.pass e duration, twap w.fail e duration)

/-- A later permissionless seal cannot give extra weight to the final price. -/
def ClockNoDrift : Prop := ∀ (w : Window) (a b : UInt64),
  w.deadline ≤ a → w.deadline ≤ b →
  ((sealHandler a).compute w a).eval = ((sealHandler b).compute w b).eval

/-- Without a sample both outcomes still have the same initial observation
    and zero sum. Equal histories always tie and therefore cannot pass. -/
def ClockTie : Prop := ∀ (slot : UInt64) (w : Window) (t : Wide × Wide) (gap : UInt8),
  w.pass = w.fail → ((sealHandler slot).compute w slot).eval = .ok t →
    t.1 = t.2 ∧ wins t.1.hi t.1.lo t.2.hi t.2.lo gap = false

/-- A missing post-delay sample or a zero accumulator on either side
    sets the gap flag, so no comparison can return PASS. -/
def ClockCoverage : Prop := ∀ (w : Window),
  let gap : UInt8 := if Timed.covered w then 0 else 1
  gap = 0 ↔
    w.start < w.last ∧ (w.pass.total.lo ≠ 0 ∨ w.pass.total.hi ≠ 0) ∧
      (w.fail.total.lo ≠ 0 ∨ w.fail.total.hi ≠ 0)

def ClockMissingFails : Prop := ∀ (w : Window) (t : Wide × Wide),
  let gap : UInt8 := if Timed.covered w then 0 else 1
  (w.last ≤ w.start ∨ (w.pass.total.lo = 0 ∧ w.pass.total.hi = 0) ∨
    (w.fail.total.lo = 0 ∧ w.fail.total.hi = 0)) →
    gap = 1 ∧ wins t.1.hi t.1.lo t.2.hi t.2.lo gap = false

open Observe in
def ClockWrites : Prop := ∀ (slot : UInt64) (v : Sample) (n : Next) (w : Window) (t : Wide × Wide),
  (sampleHandler slot).targets 0 = pool ∧
  (sampleHandler slot).fields 0 v slot n = Pool.set [.lastSlot n.last,
    .pObsLo n.pass.observed.lo, .pObsHi n.pass.observed.hi, .pSumLo n.pass.total.lo, .pSumHi n.pass.total.hi,
    .fObsLo n.fail.observed.lo, .fObsHi n.fail.observed.hi, .fSumLo n.fail.total.lo, .fSumHi n.fail.total.hi,
    .sObsLo n.spot.observed.lo, .sObsHi n.spot.observed.hi, .sSumLo n.spot.total.lo, .sSumHi n.spot.total.hi] ∧
  (sealHandler slot).targets 0 = decision ∧
  (sealHandler slot).fields 0 w slot t = Decision.set [
    .header 0 (if Timed.covered w then 0 else 1) 0,
    .passLow t.1.lo, .passHigh t.1.hi, .failLow t.2.lo, .failHigh t.2.hi, .coveredThrough w.deadline]

def ClockBounds : Prop := ∀ slot : UInt64,
  (configureHandler slot).toUpdateN.Bounded ∧ (configureHandler slot).toUpdateN.Safe ∧
  (issueHandler slot).toUpdateN.Bounded ∧ (issueHandler slot).toUpdateN.Safe ∧
  (startHandler slot).toUpdateN.Bounded ∧ (startHandler slot).toUpdateN.Safe ∧
  (sampleHandler slot).toUpdateN.Bounded ∧ (sampleHandler slot).toUpdateN.Safe ∧
  (sealHandler slot).toUpdateN.Bounded ∧ (sealHandler slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
