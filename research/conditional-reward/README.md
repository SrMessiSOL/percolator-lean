# Conditional Reward without a spot pool

This is an offline experiment on the fork. It starts at the snapshot of
[PR 11](https://github.com/SrMessiSOL/percolator-lean/pull/11) at
[613b0e4d](https://github.com/SrMessiSOL/percolator-lean/commit/613b0e4d8b32400baeddd7a69398986c7218c26e).
All production code from that snapshot is still present. Nothing routes
funds through the experiment. The only changes are in this directory and
[its fork-only workflow](../../.github/workflows/conditional-reward.yml).

**Current B experiment.** Both prices come from users. Reward can buy
residual supply at the observed price, subject to a cap, and burn only
the COIN it buys in the selected outcome. Every tied book uses the lowest
maximum-volume price. A veto must improve on the original price ratio.
There is one deliberately open case for a ratio at the top of the grid.
The simulation requires an explicit choice of ceiling experiment, with
no default.

## The veto hurdle

The upstream [Governance predicate](../../Percolator/Governance/Impl/Layout.lean)
requires a strict majority relative to the larger of snapshot and current
supply. For a veto it also requires more affirmative votes than the
original proposal, with an exception for unanimity. After burns or
issuance the raw count and support fraction can move in opposite directions.
In [issue 456](https://github.com/aeyakovenko/percolator-lean/issues/456)
Anatoly Yakovenko proposed comparing fractions while preserving the
unanimity exception. That issue concerns coin votes. The following use
of conditional prices is an experiment on the fork.

[NativeVeto.lean](NativeVeto.lean) imports the upstream proof for
`strictVetoMajority`. If the original approval has 60 of 100 votes,
65 of 100 clears that vote threshold while 52 of 80 does not. Both vetoes
have 65 percent support. With unchanged supply the fractional criterion
agrees with the original predicate for bounded votes. A price-only market
cannot recover these absolute votes from a ratio.

For the original decision keep the immutable slot-weighted sums **P**
(approve) and **F** (reject) bound to its realm, address and proposal
number. For the veto use **V** (revoke) and **K** (keep). The four
accumulators must come from complete intervals with positive external
crossing. Weights are the actual scheduled slot counts. Both outcomes
in a pair share the same denominator. The original decision must have
passed with P greater than F.

```text
revoke exactly when V > K and V * F > P * K       (strict experiment)
minimum integer V = max(K, floor(P * K / F)) + 1
```

This is equivalent to requiring the normalized price V / (V + K) to
exceed both one half and P / (P + F). It adds no fixed percentage.
The normalized price describes a relative market valuation. It is
neither an ownership share nor a probability. [Strength.lean](Strength.lean)
proves normalization, the smallest integer hurdle and invariance to
independent changes of units across the two decisions. [Decision.lean](Decision.lean)
connects the comparison to the proposal identity, delivery deadline and
the Reward spend of the selected outcome.

| Original P / F | Veto V / K | Economic and governance outcome |
| --- | --- | --- |
| 6 / 5 | 11 / 10 | KEEP trades settle. Revocation has less relative support. |
| 6 / 5 | 12 / 10 | KEEP trades settle. Matching the ratio is insufficient. |
| 6 / 5 | 13 / 10 | REVOKE trades settle and the change is cancelled on timely delivery. |
| 6 / 5 | Incomplete | No trades. Return all collateral and leave the original change in force. |

No division or display rounding occurs in this decision. For example,
13 against 1.5 over equal-length observations displays as 13 against 1
at whole-tick precision. It cannot qualify as a 13 / 1 ceiling match.
[Weighted.lean](Weighted.lean) proves bounds on the exact sums. With
positive slots, reaching an endpoint requires every observation to be
at that endpoint. Prices and total voting duration below 2^64 give sums
below 2^128 and cross products below 2^256. Python uses arbitrary-precision
integers. The deployed program would need appropriately wide operations.

### Unresolved ceiling exception

Both experiments require the same grid before the decision opens. When
the original approval is at the highest tick against the lowest tick,
no subsequent pair can strictly exceed it. Unanimity is possible for
coins, but a positive KEEP price makes a normalized price of one impossible.
A grid endpoint gives no evidence that every holder agrees.

| Explicit experiment | Veto matches the same maximum ratio | All other cases |
| --- | --- | --- |
| `strict` | KEEP | Strict hurdle |
| `match-ceiling` | REVOKE | Strict hurdle |

The [pair enumeration](test_relative_veto.py) covers all 1,792 qualifying
quadruples on ticks 1 through 8. Of the vetoes with V greater than K,
368 are weaker than the original, 48 equal it and 368 are stronger.
Only the 8 / 1 versus 8 / 1 case changes across the two experiments.
No exception has been adopted. These counts are mathematical fixtures.

## 1. Where the price comes from

The baseline is [StartEpoch](../../Percolator/Reward/Impl/StartEpoch.lean),
[SettleEpoch](../../Percolator/Reward/Impl/SettleEpoch.lean) and
[ClaimQuote](../../Percolator/Reward/Impl/ClaimQuote.lean). For a pot Q,
virtual bids V and total real tenders B, gross liability in quote atoms is
`floor(Q * B / (B + V))` when B is positive. Each receipt for b lots gets
`floor(Q * b / (B + V))`. Rounding residue stays reserved. Q less gross
liability rolls over. The ordinary COIN settlement burns all B.

Two copies with identical Q and V compare the unit values
`Q / (B_PASS + V)` and `Q / (B_FAIL + V)`. Before rounding, the branch
with fewer tendered lots wins. A seller can reverse that comparison by
offering extra COIN on the losing branch and getting it back. This is a
problem with using those two hypothetical copies for governance.
[Signal.lean](Signal.lean) proves the reversal for arbitrary common V.

In the proposed experiment, users post collateralized bids and asks in
USDC per COIN lot for each outcome. A fixed positive grid and paired time
windows are known in advance. At each tick p, compute

- D(p), the lots bid by users at p or higher.
- S(p), the lots offered by users at p or lower.
- M(p), the smaller of D(p) and S(p).

Select the lowest price maximizing M subject to the fixed positive depth requirement.
Only user orders contribute. A seller without a peer buyer produces no
price, even with a large funded pot. Real users still need COIN, for
example from Incentives, and USDC. They can supply them per proposal.
No initial issuance, standing spot pool or permanent protocol inventory
is assumed.

After peer crossing, the trial buys up to
`min(S(p) - M(p), max(0, floor(Q / p) - V))` additional lots for Reward.
The per-batch Q is the most that can be spent. Its V is an input fixed
before clearing. The inverse demand curve is an experimental way to
respect Reward's reserve price. It does not implement the native receipt
contract. A post-resolution dust batch is never used as a price source.

For instance, Q = 120,000 quote atoms, V = 1,200 lots, p = 50 atoms and
400 leftover lots imply a purchase of 400 for 20,000 atoms. Native Reward
with exactly those 400 tenders would owe 30,000 atoms gross.
[Cap.lean](Cap.lean) proves the trial spends no more than native gross
liability at that same quantity. [Bridge.lean](Bridge.lean) specializes
this inequality to an actual successful
[settlePlan](../../Percolator/Reward/Proofs/SettleEpochChecks.lean).
The trial cannot alter the terms of existing Reward receipts. A live system
would require a separately authorized order type, accounts and burn path.
A change in Q cannot change the reference price with fixed user orders.
Users may still change their orders in response to Q.

## 2. What an influential order pays

On a valid decision, both conditional books incur fees. Each bid at or
above the clearing price and each ask at or below it pays in USDC on its
entire eligible quantity at that price, independent of priority, execution
or winning side. Ineligible orders pay zero. The seller must deposit USDC
as well as COIN. The fee is segregated for future Reward buybacks and burns.
It cannot add to either current cap. The model never charges the protocol
for its own purchase.

Across batches the same trader posts the larger of their two cumulative
principal requirements in each asset, plus the **sum** of both possible
fee holds. For a bid the fee hold uses its limit. For an ask the test uses
the highest permitted tick. Actual charges use the observed price. Only
one principal plan executes, so the unused principal and excess fee holds
return to each trader. Without a finite tick ceiling or another enforceable
bound, the seller fee hold would be undefined.

[Fee.lean](Fee.lean) studies a coalition of any number of orders. If its
removal moves one unique clearing tick to another, crossed volume at the
original tick must decrease. At least some of its lots were eligible there.
A positive proportional charge that covers the exact rational amount
therefore costs at least one quote atom, even for multiple wallets. The
proof uses a fixed grid and fixed orders of everyone else. It says nothing
about a trader's outside gains, net P&L, beneficial ownership or honest
reporting.

| Observation | What the test shows |
| --- | --- |
| PASS 5, FAIL 6 | Adding a two-lot ask at 4 in FAIL makes the prices 5 and 4. The seller gets the losing principal back but owes the valid-round fee. |
| Three one-lot asks replace that ask | Removing any one still leaves FAIL at 4. A per-order pivotal test would charge none. Eligible quantity covers all three. |
| Full participation by the new seller in both worlds | [Exposure.lean](Exposure.lean) shows the seller can still flip the result. Other orders may be unfilled. |
| Rounding trial on 10,000 USDC of eligible notional in one branch | At 1, 5, 10 or 25 basis points the fees are respectively 1, 5, 10 or 25 USDC. These are sensitivity inputs only. |

B rounds the USDC fee up per eligible order in each outcome. On a losing order for
two lots at four quote atoms and a test fee rate of one percent, rounding
up charges one atom and rounding down charges zero. Only the former meets
the positive-coverage hypothesis. No rate, minimum
depth, lot size, grid, fee cap or slot schedule is selected for deployment.
A positive fee is a lower bound on gross payment. It gives no guarantee
of sufficient deterrence.

## 3. Vetoes without future fee income

Reserve a proposal cap and an independent veto cap before opening.
Cash must already be available after outstanding obligations. Exclude
insurance, buffer, trader balances, pending claims including rounding
residue, active pots and other commitments. A future fee forecast cannot
fill a shortfall. Keep both schedules fixed. Across batches a cap is
cumulative. Across PASS and FAIL it backs mutually exclusive outcomes.
Across a proposal and its veto add both caps because both can settle.

For an approval, keep the unused veto budget until expiry. If scheduling
never happens, expiry follows the apply deadline. If a change is scheduled,
use its actual activation boundary. In particular, late scheduling can
extend the hold past the original deadline. A rejected or void proposal
has no target left for a veto. A matching successful veto before scheduling
prevents application. For an already scheduled action, revocation must
reach Incentives strictly before activation. A failed or void veto leaves
the change in force.

[ApplyRate](../../Percolator/Incentives/Impl/ApplyRate.lean) allows scheduling
before `votingEnd + (delay + 2) * epochLength`.
[Veto](../../Percolator/Incentives/Impl/Veto.lean) checks the current epoch
against activation. For a delay of D epochs, length E and voting duration T,
[Window.lean](Window.lean) proves the tight condition for every scheduling
offset with a full epoch of aggregate launch and delivery margin.

```text
T + E <= (D - 1) * E
```

For T = 80 and E = 32, D = 5 leaves 128 usable slots in the worst case.
D = 4 leaves 96, below 112. Sufficient time and funds do not guarantee
participation or timely delivery. A production implementation must bind
the reserve and timing checks to publication of the approval, observe
scheduling even through a direct Incentives call and deliver cancellation
and revocation atomically. A client-only check cannot enforce this.

[Veto.lean](Veto.lean) models the externally determined deadline and a
single final veto verdict. [escrows.py](escrows.py) exercises the absolute
slot arithmetic, proposal binding, early and late scheduling and release.
It simulates one veto attempt. Retries are outside this experiment.

An original decision first settled at or beyond its apply deadline is
void. A veto undelivered at its own deadline is also void. Expiry returns
the full principal and fee holds of that round, burns nothing for it and
releases its remaining budget once. It cannot reverse an earlier valid
settlement. The expiry path must still be invoked. Nobody is assumed to
deliver the result merely because the veto has been funded.

## 4. Missing evidence and ties

In every batch both books must meet the precommitted minimum peer depth.
A missing observation, no bids, no offers or an insufficient crossing in
either book voids the whole session. Return principal and fees from prior
batches. No protocol expenditure or burn is authorized. A valid negative
outcome settles the negative book and charges eligible orders in both.

In the previous control a veto priced 6 to 5 against an original approval
of 11 to 10 won. An additional ask for one lot at 4 made the maximum
volume equal at 4, 5 and 6 in REVOKE. Requiring a unique tick refunded
everything. The range of possible outcomes also overlapped KEEP at 5.

With lowest-tick priority fixed in advance, the same case is **4 against
5**. KEEP trades settle. The added seller gets the losing principal back
and pays the fee on one eligible lot at 4. This choice favors buyers when
there are multiple maximizing prices. It applies symmetrically in every
book, including the original decision.

[Priority.lean](Priority.lean) proves that adding accepted orders while
retaining all existing orders cannot reduce the maximum crossed depth.
A price change under fixed priority requires increased volume at the new
price. [Link.lean](Link.lean) relates this to a strictly positive rounded
charge on the added orders, including arbitrary interleavings. This rules
out the previous free invalidation by adding orders to a complete session,
provided it settles on time. It does not bound outside payoffs, guarantee
delivery, or cover withdrawing or displacing other users' orders.

The range analysis and unique-only settlement functions remain as controls.
The active research route is `Hold` → `settle_low_trial`. It has no
fallback to a spot price, a previous trade or a protocol-only quote.

[Sensitivity.lean](Sensitivity.lean) studies deleting up to K lots per
book per interval. A new maximizer must have been within K lots of the
original peak. A peak of at least minimum depth plus K preserves depth.
A lead above K over all other ticks preserves uniqueness. The diagnostic
does not impose an additional volume hurdle on a veto.

## 5. Verification boundary and reproduction

| Evidence | Coverage |
| --- | --- |
| [Budget.lean](Budget.lean) | Aggregate funding of exclusive plans, cumulative spend, old claims, veto isolation, conservation of both assets, terminal closure and full release. |
| [Claims.lean](Claims.lean) | Proposal-bound credits, conservation after withdrawal and no second claim given distinct pending owners. |
| [Fee.lean](Fee.lean) | Positive proportional payment, coverage under splitting and separate fee escrow. |
| [auction.py](auction.py) and [the auction tests](test_auction.py) | Integer fills, fees, principal, proceeds, refunds, burn and carry. Order within a price level follows input order in this simulation. |
| [Veto tests](test_escrows.py) and [relative veto tests](test_relative_veto.py) | Frozen budgets and schedules, voting windows, ceiling comparison, exact ratios, late refunds, identity and balances across both settlements. |
| [Sensitivity tests](test_sensitivity.py) | 729 books, 19,143 deletion profiles of up to three lots, and 108 paired profiles covering 162 maximizing price combinations. |

Reading the 19,143 comparisons as additions to the smaller book, 15,502
already had a sufficient cross. None lost it. All 4,878 changes of the
selected price incurred a positive charge on the added group. Of those,
4,186 involved ties and 692 changed one unique price to another.

From the root of the fork, the lightweight checks use Python 3.10 or newer
and the repository's pinned Lean.

```sh
(
  set -e
  cd research/conditional-reward
  python3 -B -m unittest discover -v
  export LEAN_PATH="$PWD"
  for f in *.lean; do
    case "$f" in Bridge.lean|NativeVeto.lean|Link.lean|Decision.lean) continue ;; esac
    lean -DwarningAsError=true -o "${f%.lean}.olean" "$f"
  done
  lean -DwarningAsError=true Link.lean
  lean -DwarningAsError=true Decision.lean
)
```

For the upstream comparisons, run the following from the root after
the lightweight steps have built Cap and Strength.

```sh
lake build Percolator.Reward.Proofs.SettleEpochChecks Percolator.Governance.Proofs.Decide
lake env bash -c 'export LEAN_PATH="$PWD/research/conditional-reward:$LEAN_PATH"; lean -DwarningAsError=true research/conditional-reward/NativeVeto.lean'
lake env bash -c 'export LEAN_PATH="$PWD/research/conditional-reward:$LEAN_PATH"; lean -DwarningAsError=true research/conditional-reward/Bridge.lean'
```

These are composable mathematical results and executable examples.
The theorems do not prove a refinement from Python to Lean or from matching
to authenticated Solana transfers. The prototype excludes a single account
trading both directions in one book. It cannot identify common control
across accounts. No on-chain handler, overflow-safe implementation, order
data availability mechanism, custody adapter, deployment, read-bound
certificate or end-to-end incentive guarantee is claimed. Existing PR 11
verification applies to its own implementation.
