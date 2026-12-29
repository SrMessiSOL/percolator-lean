import Init

/-!
Executable economic model of a spot pool and two mutually exclusive conditional pools.
Based on the market behavior of metaDAOproject/programs at
9736d016c3d1ee39560d8aee6a1148769f3e2e3a, programs/futarchy.
All amounts are token atoms. Products use exact Nat arithmetic.
State transitions return none on invalid balances or failed postconditions.
The DAO model fixes one fee at launch. Arithmetic helpers accept explicit arguments
for comparison against Rust. This is an executable specification for the DSL port.
-/
namespace Percolator.Futarchy.Model

inductive Direction where
  | buy  -- quote → base
  | sell -- base → quote
  deriving BEq, Repr

inductive Outcome where
  | pass | fail
  deriving BEq, Repr

inductive Market where
  | spot | pass | fail
  deriving BEq, Repr

structure Pool where
  base : Nat
  quote : Nat
  baseFees : Nat := 0
  quoteFees : Nat := 0
  deriving BEq, Repr

structure Pools where
  spot : Pool
  pass : Pool
  fail : Pool
  deriving BEq, Repr

private def limit : Nat := 2^64 - 1

def Pool.valid (p : Pool) : Bool :=
  p.base > 0 && p.quote > 0 &&
  p.base + p.baseFees ≤ limit && p.quote + p.quoteFees ≤ limit

def Pool.k (p : Pool) : Nat := p.base * p.quote

private def Pools.branch (s : Pools) (o : Outcome) : Pool :=
  let p := if o == .pass then s.pass else s.fail
  ⟨s.spot.base + p.base, s.spot.quote + p.quote,
   s.spot.baseFees + p.baseFees, s.spot.quoteFees + p.quoteFees⟩

def Pools.valid (s : Pools) : Bool :=
  s.spot.valid && s.pass.valid && s.fail.valid &&
  (s.branch .pass).valid && (s.branch .fail).valid

/-- Each conditional pool holds a different claim on the same half of the assets. -/
def launch (spot : Pool) (minBase minQuote : Nat) : Option Pools := do
  guard spot.valid
  let half : Pool := { base := spot.base / 2, quote := spot.quote / 2 }
  guard (half.base ≥ minBase && half.quote ≥ minQuote)
  let retained := { spot with base := spot.base - half.base, quote := spot.quote - half.quote }
  let pools : Pools := ⟨retained, half, half⟩
  guard pools.valid
  return pools

/-- Only the winning pool and its fee balances return to spot. -/
def settle (pools : Pools) (winner : Outcome) : Option Pool := do
  guard pools.valid
  return pools.branch winner

/-- Protocol fees round up. Rounding the constant-product output down preserves k. -/
def swap (p : Pool) (d : Direction) (gross bps : Nat) : Option (Pool × Nat) := do
  guard (p.valid && gross ≤ limit && bps ≤ 10000)
  let net := gross * (10000 - bps) / 10000
  let fee := gross - net
  let (x, y) := if d == .buy then (p.quote, p.base) else (p.base, p.quote)
  let out := net * y / (x + net)
  let next : Pool := match d with
    | .buy => ⟨y - out, x + net, p.baseFees, p.quoteFees + fee⟩
    | .sell => ⟨x + net, y - out, p.baseFees + fee, p.quoteFees⟩
  guard (next.valid && next.k ≥ p.k)
  return (next, out)

private def Pool.credit (p : Pool) (d : Direction) (amount : Nat) : Pool :=
  match d with
  | .buy => { p with baseFees := p.baseFees + amount }
  | .sell => { p with quoteFees := p.quoteFees + amount }

/-- One fee-free round trip on a snapshot after the direct swap. The second
    result is extra output for the trader. Unpaired claims go to fee balances. -/
private def route (s : Pools) (m : Market) (d : Direction) (x : Nat) :
    Option (Pools × Nat) := do
  let rev : Direction := if d == .buy then .sell else .buy
  if m == .spot then
    let (spot, y) ← swap s.spot rev x 0
    let (pass, a) ← swap s.pass d y 0
    let (fail, b) ← swap s.fail d y 0
    let paired := min a b
    guard (paired ≥ x)
    return (⟨spot, pass.credit d (a - paired), fail.credit d (b - paired)⟩, paired - x)
  else
    let (p, a) ← swap s.pass rev x 0
    let (f, b) ← swap s.fail rev x 0
    let paired := min a b
    let (spot, y) ← swap s.spot d paired 0
    guard (y ≥ x)
    let gain := y - x
    -- Convert each unmatched remainder at the reserves after the reverse leg.
    let (pass, u) ← swap p d (a - paired) 0
    let (fail, v) ← swap f d (b - paired) 0
    if m == .pass then
      return (⟨spot, pass, fail.credit d (gain + v)⟩, gain + u)
    else
      return (⟨spot, pass.credit d (gain + u), fail⟩, gain + v)

/-- Stop at the first non-improving trial. All trials start from the same state. -/
private def arbitrage (post : Pools) (m : Market) (d : Direction) (direct : Nat) :
    Pools × Nat := Id.run do
  let step := direct / 100
  let mut best := (post, 0)
  if step == 0 then return best
  for i in [1:101] do
    let some trial := route post m d (i * step) | break
    if trial.2 ≤ best.2 then break
    best := trial
  return best

private def Pool.totals (p : Pool) (d : Direction) : Nat × Nat :=
  let b := p.base + p.baseFees
  let q := p.quote + p.quoteFees
  if d == .buy then (q, b) else (b, q)

/-- Check each possible settlement independently. A spot trade affects both
    outcomes, while a conditional trade leaves the opposite outcome unchanged. -/
def conserved (before after : Pools) (m : Market) (d : Direction) (gross out : Nat) : Bool :=
  let check := fun (o : Outcome) (market : Market) =>
    let (x, y) := (before.branch o).totals d
    let (x', y') := (after.branch o).totals d
    if m == .spot || m == market then x' == x + gross && y' + out == y
    else x' == x && y' == y
  check .pass .pass && check .fail .fail

/-- Atomic exchange. Slippage is checked against the total paid to the trader. -/
def trade (before : Pools) (market : Market) (d : Direction) (gross bps minOut : Nat) :
    Option (Pools × Nat) := do
  guard before.valid
  let pool := match market with
    | .spot => before.spot
    | .pass => before.pass
    | .fail => before.fail
  let (p, direct) ← swap pool d gross bps
  let post := match market with
    | .spot => { before with spot := p }
    | .pass => { before with pass := p }
    | .fail => { before with fail := p }
  let (after, bonus) := arbitrage post market d direct
  let out := direct + bonus
  guard (after.valid && out ≥ minOut && out ≤ limit)
  guard (after.spot.k ≥ before.spot.k && after.pass.k ≥ before.pass.k &&
         after.fail.k ≥ before.fail.k)
  guard (conserved before after market d gross out)
  return (after, out)

/-! ## Oracle and lifecycle

Prices are quote per base, scaled by 10^12. Time is Unix seconds.
The previous observation applies to the elapsed interval. A trade can update the
observation once a minute and can only move it by the configured absolute step.
-/

structure Oracle where
  start : Nat
  last : Nat
  observed : Nat
  maxChange : Nat
  total : Nat := 0
  deriving BEq, Repr

def Oracle.accrue (o : Oracle) (now : Nat) : Nat :=
  (o.total + o.observed * (now - max o.last o.start)) % (2^128)

def Oracle.tick (o : Oracle) (now : Nat) (p : Pool) : Oracle :=
  if now < o.last + 60 || p.base == 0 || p.quote == 0 then o
  else
    let price := p.quote * 10^12 / p.base
    let next := min (o.observed + o.maxChange) (max price (o.observed - o.maxChange))
    { o with last := now, observed := next, total := o.accrue now }

def Oracle.twap (o : Oracle) (now : Nat) : Option Nat := do
  guard (now ≥ o.last && o.last > o.start && o.total > 0)
  return o.accrue now / (now - o.start)

structure Live where
  pools : Pools
  passOracle : Oracle
  failOracle : Oracle
  finish : Nat
  liquidityGap : Bool := false
  deriving BEq, Repr

inductive Phase where
  | spot (p : Pool)
  | voting (v : Live)
  deriving BEq, Repr

structure Dao where
  feeBps : Nat
  phase : Phase
  spotOracle : Oracle
  treasuryBase : Nat := 0
  treasuryQuote : Nat := 0
  deriving BEq, Repr

/-- A new decision uses half of each live spot reserve. The LP remains in the DAO. -/
def Dao.openVote (a : Dao) (now duration delay initial maxChange minBase minQuote : Nat) : Option Dao := do
  let .spot p := a.phase | none
  guard (now ≥ a.spotOracle.last && delay < duration && initial < 2^128 && maxChange < 2^128)
  let pools ← launch p minBase minQuote
  let oracle : Oracle := ⟨now + delay, now, initial, maxChange, 0⟩
  return { a with phase := .voting ⟨pools, oracle, oracle, now + duration, false⟩ }

/-- No fee argument is accepted from the trader. The same DAO rate applies to every venue. -/
def Dao.exchange (a : Dao) (now : Nat) (m : Market) (d : Direction) (gross minOut : Nat) :
    Option (Dao × Nat) := do
  guard (now ≥ a.spotOracle.last)
  match a.phase with
  | .spot p =>
    guard (m == .spot)
    let (next, out) ← swap p d gross a.feeBps
    guard (out ≥ minOut)
    return ({ a with phase := .spot next, spotOracle := a.spotOracle.tick now p }, out)
  | .voting v =>
    guard (now ≥ v.passOracle.last && now ≥ v.failOracle.last)
    let (pools, out) ← trade v.pools m d gross a.feeBps minOut
    let next := { v with
      pools := pools
      passOracle := v.passOracle.tick now v.pools.pass
      failOracle := v.failOracle.tick now v.pools.fail }
    return ({ a with phase := .voting next, spotOracle := a.spotOracle.tick now v.pools.spot }, out)

/-- Incomplete observations defer settlement. A known liquidity gap or tie fails.
    The configured premium is zero. -/
def Live.result (v : Live) (now : Nat) : Option Outcome := do
  guard (now ≥ v.finish)
  if v.liquidityGap then return .fail
  let passPrice ← v.passOracle.twap now
  let failPrice ← v.failOracle.twap now
  return if failPrice > 0 && passPrice > failPrice then .pass else .fail

def Dao.resolve (a : Dao) (now : Nat) : Option (Dao × Outcome) := do
  let .voting v := a.phase | none
  let winner ← v.result now
  let p ← settle v.pools winner
  return ({ a with phase := .spot p }, winner)

/-- One collection transfers both redeemable fee balances in full. Never count
    mutually exclusive claims as two assets. Trading reserves stay in the LP. -/
def Dao.collect (a : Dao) : Option Dao := do
  let .spot p := a.phase | none
  let base := a.treasuryBase + p.baseFees
  let quote := a.treasuryQuote + p.quoteFees
  guard (base ≤ limit && quote ≤ limit)
  return { a with
    treasuryBase := base
    treasuryQuote := quote
    phase := .spot { p with baseFees := 0, quoteFees := 0 } }

theorem collectAll (a b : Dao) (p : Pool) (spot : a.phase = .spot p) (ok : a.collect = some b) :
    b.treasuryBase = a.treasuryBase + p.baseFees ∧
    b.treasuryQuote = a.treasuryQuote + p.quoteFees ∧
    b.phase = .spot { p with baseFees := 0, quoteFees := 0 } ∧ b.feeBps = a.feeBps := by
  simp [Dao.collect, spot, guard] at ok
  split at ok
  · cases ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  · change (none : Option Dao) = some b at ok
    cases ok

/-- A pending market never pays out unredeemed conditional fees. -/
theorem noEarlyCollection (a : Dao) (v : Live) (pending : a.phase = .voting v) :
    a.collect = none := by
  simp [Dao.collect, pending]

/-- No amount can be swept twice, even if the collection instruction is repeated. -/
theorem collectOnce (a b : Dao) (ok : a.collect = some b) : b.collect = some b := by
  cases phase : a.phase with
  | voting v => rw [noEarlyCollection a v phase] at ok; cases ok
  | spot p =>
    simp [Dao.collect, phase, guard] at ok
    split at ok
    · rename_i fits
      cases ok
      simp [Dao.collect, guard, fits]
    · change (none : Option Dao) = some b at ok
      cases ok

/-- Resolution counts spot fees plus exactly one branch of conditional fees, by asset. -/
theorem redeemableFees (s : Pools) (winner : Outcome) (p : Pool) (ok : settle s winner = some p) :
    let claim := match winner with | .pass => s.pass | .fail => s.fail
    p.baseFees = s.spot.baseFees + claim.baseFees ∧
    p.quoteFees = s.spot.quoteFees + claim.quoteFees := by
  simp [settle, guard] at ok
  split at ok
  · cases ok
    cases winner <;> exact ⟨rfl, rfl⟩
  · change (none : Option Pool) = some p at ok
    cases ok

section Tests
private def balanced : Pool := ⟨100000000, 100000000, 0, 0⟩
private def three : Pools := ⟨balanced, balanced, balanced⟩

#guard launch ⟨201, 405, 7, 9⟩ 100 202 ==
  some ⟨⟨101, 203, 7, 9⟩, ⟨100, 202, 0, 0⟩, ⟨100, 202, 0, 0⟩⟩
#guard (launch ⟨1, 405, 0, 0⟩ 0 0).isNone
#guard swap balanced .sell 201 50 == some (⟨100000199, 99999802, 2, 0⟩, 198)
#guard (swap balanced .buy 100 10001).isNone
#guard (trade three .spot .buy 1000000 50 990073).map Prod.snd == some 990073
#guard (trade three .spot .buy 1000000 50 990074).isNone

private def uneven : Pools :=
  ⟨{ balanced with base := 110000000 }, balanced, { balanced with quote := 110000000 }⟩
private def bought := trade uneven .pass .buy 1000000 50 0
#guard bought.map Prod.snd == some 1083708
#guard bought.map (fun r => r.1.fail.baseFees) == some 170899
#guard (bought.bind fun r => settle r.1 .pass) == some ⟨208916292, 200995000, 0, 5000⟩
#guard (bought.bind fun r => settle r.1 .fail) == some ⟨209829101, 210000000, 170899, 0⟩
#guard (trade three .fail .sell 1000000 50 0).map Prod.snd == some 985197

private def clock : Oracle := ⟨30, 0, 10^12, 10^11, 0⟩
#guard clock.tick 59 balanced == clock
private def capped := clock.tick 60 { balanced with quote := 200000000 }
#guard capped.observed == 1100000000000
#guard capped.total == 30000000000000
#guard capped.twap 120 == some 1066666666666
#guard (clock.twap 60).isNone

private def dao : Dao := ⟨50, .spot { balanced with baseFees := 27 }, clock, 1, 2⟩
private def live := dao.openVote 0 180 0 (10^12) (10^12) 1 1
#guard (live.bind (·.collect)).isNone
#guard (live.bind (·.openVote 0 180 0 (10^12) (10^12) 1 1)).isNone
#guard (live.bind (·.resolve 180)).isNone
private def exampleVote (m : Market) (d : Direction) : Option (Dao × Outcome) := do
  let a ← live
  let (b, _) ← a.exchange 60 m d 1000000 1
  let (c, _) ← b.exchange 120 .spot .buy 10000 1
  let (idle, outcome) ← c.resolve 180
  let swept ← idle.collect
  guard (swept.collect == some swept)
  return (swept, outcome)
#guard (exampleVote .pass .buy).map Prod.snd == some .pass
#guard (exampleVote .fail .buy).map Prod.snd == some .fail
#guard (exampleVote .spot .sell).map Prod.snd == some .fail
#guard (exampleVote .pass .buy).map (fun x => x.1.treasuryQuote) == some 5052
#guard (exampleVote .spot .sell).map (fun x => x.1.treasuryBase) == some 5028
end Tests

end Percolator.Futarchy.Model
