import Std

/-!
# Fee auction accounting in token atoms

This model starts at settlement, with the cap on the pot and the virtual
bid supplied by the opening calculation. The goal is the quote side alone.
Only collected fees and rollover are available to a new auction. Pending
claims are liabilities. Matched quote and acquired COIN track the cumulative
contributions to the protocol pool, including after it opens.

These statements concern natural-number accounting. Correspondence with
the executable handlers, token transfers and the compiled code is separate.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Seed.Audit

structure Book where
  rollover : Nat
  pending : Nat
  matched : Nat
  coin : Nat
  burned : Nat

structure Round where
  fees : Nat
  cap : Nat
  bids : Nat
  virtual : Nat

def pot (goal : Nat) (s : Book) (r : Round) : Nat :=
  let available := s.rollover + r.fees
  min r.cap (if s.matched < goal then available / 2 else available)

/-- Reward books the aggregate payment before individual receipts round down. -/
def paid (goal : Nat) (s : Book) (r : Round) : Nat :=
  pot goal s r * r.bids / (r.bids + r.virtual)

def settle (goal : Nat) (s : Book) (r : Round) : Book :=
  let payment := paid goal s r
  let funding := s.matched < goal
  let paired := if funding then payment else 0
  { rollover := s.rollover + r.fees - payment - paired
    pending := s.pending + payment
    matched := s.matched + paired
    coin := s.coin + (if funding then r.bids else 0)
    burned := s.burned + (if funding then 0 else r.bids) }

/-- Even a round crossing the goal contributes its entire purchase. -/
def FundingRound : Prop := ∀ (goal : Nat) (s : Book) (r : Round),
  s.matched < goal →
  let t := settle goal s r
  let p := paid goal s r
  p ≤ pot goal s r ∧ 2 * pot goal s r ≤ s.rollover + r.fees ∧
    t.rollover + 2 * p = s.rollover + r.fees ∧
    t.pending = s.pending + p ∧ t.matched = s.matched + p ∧
    t.coin = s.coin + r.bids ∧ t.burned = s.burned

/-- All available quote may enter the pot subject to Reward's own cap. -/
def BurningRound : Prop := ∀ (goal : Nat) (s : Book) (r : Round),
  goal ≤ s.matched →
  let t := settle goal s r
  let p := paid goal s r
  pot goal s r = min r.cap (s.rollover + r.fees) ∧
    t.rollover + p = s.rollover + r.fees ∧
    t.pending = s.pending + p ∧ t.matched = s.matched ∧
    t.coin = s.coin ∧ t.burned = s.burned + r.bids

def EmptyRound : Prop := ∀ (goal : Nat) (s : Book) (r : Round),
  r.bids = 0 → settle goal s r = { s with rollover := s.rollover + r.fees }

/-- With the same denominator, the sum of rounded receipt payments fits
    the amount booked at settlement. This includes the zero-bid case. -/
def ClaimsCovered : Prop := ∀ (goal : Nat) (s : Book) (r : Round) (xs : List Nat),
  xs.sum = r.bids →
  (xs.map (fun x => pot goal s r * x / (r.bids + r.virtual))).sum ≤ paid goal s r

/-- Accumulate new fees, quote actually claimed and COIN bid. A claim can
    remove at most the outstanding liability and never changes LP funding. -/
inductive History (goal : Nat) (start : Book) : Nat → Nat → Nat → Book → Prop
  | empty : History goal start 0 0 0 start
  | auction {f q b s} (r : Round) : History goal start f q b s →
      History goal start (f + r.fees) q (b + r.bids) (settle goal s r)
  | claim {f q b s} (amount : Nat) : History goal start f q b s → amount ≤ s.pending →
      History goal start f (q + amount) b { s with pending := s.pending - amount }

/-- Quote and COIN balance independently over any finite history. Once
    the goal is met every subsequent purchase burns, even across claims. -/
def BalancedHistory : Prop := ∀ (goal : Nat) (s t : Book) (fees claimed bids : Nat),
  History goal s fees claimed bids t →
  t.rollover + t.pending + t.matched + claimed = s.rollover + s.pending + s.matched + fees ∧
    t.coin + t.burned = s.coin + s.burned + bids ∧ s.matched ≤ t.matched ∧
    (goal ≤ s.matched → t.matched = s.matched ∧ t.coin = s.coin ∧ t.burned = s.burned + bids)

/-- One additional matched quote atom requires two free quote atoms. This
    bound allows any number of future bids and claims. Only fees that can
    still enter Reward count as new money. The start is between auctions. -/
def FundingCapacity : Prop := ∀ (goal : Nat) (s t : Book) (fees claimed bids : Nat),
  History goal s fees claimed bids t →
  2 * t.matched + t.rollover ≤ 2 * s.matched + s.rollover + fees

/-- Once Core has no more quote to release, a shortfall beyond this ceiling
    cannot be overcome, even with unlimited voluntary COIN offers. -/
def ClosedShortfall : Prop := ∀ (goal : Nat) (s t : Book) (claimed bids : Nat),
  History goal s 0 claimed bids t →
  s.matched + s.rollover / 2 < goal → t.matched < goal

/-- The market has closed or is resolved with no positive PnL left to pay.
    The last fees are still in Core. They count towards capacity but only
    enter the book when Reward collects them in a subsequent auction.
    The first result is the effective matching goal, zero in burn mode. -/
def abandon (goal : Nat) (s : Book) (final idle : Bool) (finalFees : Nat) :
    Option (Nat × Book) :=
  if final = true ∧ idle = true ∧ s.matched < goal ∧
      (s.rollover + finalFees) / 2 < goal - s.matched then
    some (0, { s with rollover := s.rollover + s.matched, matched := 0,
                      coin := 0, burned := s.burned + s.coin })
  else none

/-- At the exact threshold another funding round is still possible.
    A successful exit excludes every hypothetical continuation that could
    reach the threshold using at most the remaining fees. -/
def AbandonGuard : Prop := ∀ (goal : Nat) (s : Book) (final idle : Bool) (finalFees : Nat),
  (abandon goal s final idle finalFees).isSome = true ↔
    final = true ∧ idle = true ∧ s.matched + (s.rollover + finalFees) / 2 < goal

def AbandonShortfall : Prop := ∀ (goal : Nat) (s : Book) (final idle : Bool) (finalFees : Nat),
  (abandon goal s final idle finalFees).isSome = true →
  ∀ (t : Book) (fees claimed bids : Nat), fees ≤ finalFees →
    History goal s fees claimed bids t → t.matched < goal

/-- Release exactly the protocol's paired quote and burn its COIN. No
    receipt is paid, cancelled or repurposed by the switch itself. -/
def AbandonBalances : Prop := ∀ (goal : Nat) (s : Book) (final idle : Bool)
    (finalFees nextGoal : Nat) (u : Book),
  abandon goal s final idle finalFees = some (nextGoal, u) →
  nextGoal = 0 ∧ u.matched = 0 ∧ u.coin = 0 ∧ u.rollover = s.rollover + s.matched ∧
    u.pending = s.pending ∧ u.burned = s.burned + s.coin

/-- Any sequence of claims and auctions after abandonment conserves both
    assets. The switch cannot be repeated, and the next round always has
    Reward's full budget and burns every bid. -/
def AbandonHistory : Prop := ∀ (goal : Nat) (s : Book) (final idle : Bool)
    (finalFees nextGoal : Nat) (u t : Book) (fees claimed bids : Nat),
  abandon goal s final idle finalFees = some (nextGoal, u) →
  History nextGoal u fees claimed bids t →
  t.rollover + t.pending + claimed = s.rollover + s.pending + s.matched + fees ∧
    t.burned = s.burned + s.coin + bids ∧ t.matched = 0 ∧ t.coin = 0 ∧
    (∀ (done quiet : Bool) (remaining : Nat), abandon nextGoal t done quiet remaining = none) ∧
    ∀ r, pot nextGoal t r = min r.cap (t.rollover + r.fees) ∧
      (settle nextGoal t r).burned = t.burned + r.bids

end Percolator.Futarchy.Seed.Audit
