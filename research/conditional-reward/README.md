# Conditional Reward without a spot pool

This research branch starts from [PR 11 at 613b0e4d](https://github.com/SrMessiSOL/percolator-lean/commit/613b0e4d8b32400baeddd7a69398986c7218c26e).
It adds a standalone program under [Percolator/Conditional](../../Percolator/Conditional)
alongside the original models. The production entry points and release
manifest remain unchanged.

The research history includes PR 11. To review B independently, start
at fork main and take only `Percolator/Conditional/`, `research/conditional-reward/`
and the B workflow with its trigger adjusted for the review branch.
All CI jobs reconstruct this source tree on [fork main at a6c7e9d1](https://github.com/SrMessiSOL/percolator-lean/commit/a6c7e9d12f5b183a3a4e83139a90475af8ca1416).
They exclude the spot proposal and its test helpers. The signed suite
uses three hash-checked baseline binaries from the fork's CI fixtures.

**Current B experiment.** Both prices come from users. Reward can buy
residual supply at the observed price, subject to a cap, and burn only
the COIN it buys in the selected outcome. Every tied book uses the lowest
maximum-volume price. A veto must improve on the original price ratio.
There is one deliberately open case for a ratio at the top of the grid.
The simulation requires an explicit choice of ceiling experiment, with
no default.

## The standalone Handler DSL program

[Program.lean](../../Percolator/Conditional/Program.lean) dispatches a
separate sBPF entry, `Percolator.Conditional.dispatch`. Its ordered
accounts and instruction bytes are exercised by [bank.py](bank.py),
[test_svm.py](test_svm.py) [test_delivery.py](test_delivery.py) and
[test_replacement.py](test_replacement.py).
There is no spot reserve, LP mint or Genesis allocation. The signed
fixture starts with zero COIN and obtains the first emission from
Incentives through an actual insurance receipt.

| Opcode | Operation | Effect |
| --- | --- | --- |
| 0–4 | Native Reward | Initialize, start a buyback, submit, settle and claim using the original handlers. |
| 5 | Collect | Claim accrued fees through Core into Reward rollover between ordinary auctions. |
| 6–7 | Realm and proposal | Use the original Governance records and monotonically increasing proposal IDs. |
| 8 | Configure | Create the one immutable terms PDA for this realm. Both the realm and Reward config sign. |
| 9, 24 | Open | Bind a rate or weight change (9) or a target addition (24) to a session and take both budgets in the GVRP creation slot. |
| 10–14 | Custody | Open a position for the signer and decision, deposit quote or COIN, withdraw quote or COIN. |
| 15–18 | Auction | Create paired books in order, place a collateralized order, seal one book, accumulate a sealed pair. |
| 19–20 | Settlement | Publish the decision and burn residual purchases once, then post individual receipts in any order. |
| 21–22 | Veto | Bind the original approval and spend its separate hold. Publish the verdict, burn and revoke a scheduled action atomically. |
| 23, 25 | Release | Return an unused veto hold (23) or the unspent balance after a veto (25) once. |

Each market fixes a positive starting price and step for eight ticks,
COIN atoms per lot, minimum crossed lots, fee in millionths, interval
length, per-interval pots for proposal and veto, and the ceiling mode.
Eight levels and equal windows dividing the voting period are scope
limits of this implementation. The market chooses the inputs once.
The ceiling modes are separate experiments, 0 for strict and 1 to allow
a tie only when both pairs are exactly at opposite endpoints. All
numerical examples are test inputs.

At opening, let Q be the quote cap per window, R the Reward reserve rate
in millionths and L the number of COIN atoms per lot. Each of the two
virtual quantities is `ceil(ceil(Q * R / 1_000_000) / L)` using the
same observed R. Neither a change in the ordinary auction rate nor
the receipt fees can increase the spend of this decision. The free
remainder stays available for ordinary buybacks. A valid receipt adds
its actual fee to rollover when posted. Better limit prices fill first,
then earlier submissions. Reversing the posting order leaves fills
unchanged. Anyone can post a receipt. Only the trader can withdraw.
VOID bypasses all posting and permits direct full withdrawals.

The signed client schedules an approval through the existing Incentives
instruction. Scheduling and expiry require someone to submit transactions.
The veto handler checks the live distributor or target before publication.
It uses the canonical INCA mark to distinguish a consumed weight from a
never scheduled change, including proposal zero. A superseded action
voids its still open veto when observed, refunds both sides and releases
the hold without touching the replacement. A successful veto of an
already scheduled action calls the matching Incentives handler in the
same instruction. A rejected CPI rolls back the verdict and burn.

The [workflow](../../.github/workflows/conditional-reward.yml) builds
the pinned compiler and the research entry. It fetches baseline Core,
Insurance and Incentives ELFs from a pinned commit of this fork and
checks their hashes against `programs.json`. The tests use solders
LiteSVM with real SPL instructions, separate from the offline model.
CI builds the entry with `--certify` and feeds that exact ELF to LiteSVM.
The compiler reports its separate read-bounds result in the log.
Lowering, optimization and ELF refinement certificates do not establish
that every memory access in the optimized program is bounded.
[MathProofs.lean](../../Percolator/Conditional/MathProofs.lean) checks
the arithmetic used by the entry, including the 128-bit accumulators
under the stated bounds and full 256-bit cross-products.
[ClockProofs.lean](../../Percolator/Conditional/ClockProofs.lean)
checks how the clock distinguishes an unapplied action, a live
activation, a consumed weight and a superseding proposal.
The ordinary auction in the rate-change test doubles its reserve rate
after the proposal opens. The veto still reserves one lot using the
original snapshot, where repricing would have reserved two.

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

### What the Handler proofs establish

[ReadProofs.lean](../../Percolator/Conditional/ReadProofs.lean) proves
`ChecksInside dispatch` for all 26 rows using the upstream Reward proofs
for the first five. The checks on each optional Incentives account occur
before any data read. [ReserveIndependence.lean](../../Percolator/Conditional/ReserveIndependence.lean)
applies lean-svm's SIMD-0460 bridge to the 21 local row proofs. For a
serialized input meeting the stated length and non-duplicate slot conditions,
changing growth-reserve bytes preserves the guarded query's value or error.
This scope excludes address gates, subsequent writes and external calls.

[Conservation.lean](../../Percolator/Conditional/Conservation.lean) follows
the successful computations used by the two close handlers. Its `Pairs`
witness starts at zero, seals the selected book and combines each pair
in sequence. `conserved` accepts any permutation of the resulting receipt
list. The equalities in token atoms are

* final position USDC + final free Reward + remaining veto hold =
  initial position USDC + free Reward before close + both reserved amounts
* final position COIN + burned COIN = initial position COIN.

The fee debit and the credit to future Reward cancel for every ticket.
A void round posts no receipts. `inFlight` reconciles vault balances
after any prefix by including the signed transfers still pending. It
assumes initially backed positions, an executed burn and unchanged
unrelated liabilities. `deposited` and `withdrawn` account for individual
SPL movements separately. The [signed tests](test_conservation.py)
interleave withdrawals with all 24 permutations of four tickets for
each outcome, checking the two mints, both vaults and live positions.

| Step | Proof |
| --- | --- |
| Funding and releasing a veto | [ReserveProofs](../../Percolator/Conditional/ReserveProofs.lean) |
| Coverage of both sides and per-ticket fee hold | [LockProofs](../../Percolator/Conditional/LockProofs.lean) |
| Price priority, FIFO and residual fill | [FillProofs](../../Percolator/Conditional/FillProofs.lean) |
| Checked spend caps and conversion to COIN atoms | [BatchProofs](../../Percolator/Conditional/BatchProofs.lean) |
| Fees, collateral and posting | [PostingProofs](../../Percolator/Conditional/PostingProofs.lean) and [FlowProofs](../../Percolator/Conditional/FlowProofs.lean) |
| Handler fields, transfer amounts and burn instruction | [SettlementWrites](../../Percolator/Conditional/SettlementWrites.lean) |

The proof needs a complete priority-ordered receipt witness linked to
the sealed depth and a faithful frame for unaffected positions. It
does not derive these premises for every possible on-chain history or
prove that an arbitrary external program honors its token instructions.

### Separate optimized IR gate

The pinned compiler reports **NOT CERTIFIED** for the optimized IR.
The research workflow records the native result, exercises the stricter
build separately and uses only the original `--certify` ELF in LiteSVM.
A successful research run is not a release certificate.
[ReadGate.lean](../../Percolator/Conditional/ReadGate.lean) proves necessary
conditions of the existing checker. On valid inputs with a bounded CPI
host, a reachable call to a CPI-containing helper or a reachable PDA
syscall rules out acceptance. Finding such statements in an IR dump
alone does not establish reachability. No additional checker or compiler
patch is used.

```sh
lake build --wfail Percolator.Conditional.ReserveIndependence \
  Percolator.Conditional.Conservation Percolator.Conditional.LockProofs \
  Percolator.Conditional.SettlementWrites Percolator.Conditional.ReadGate
lake build lean-svm:lean-svm Percolator.Conditional.Program
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build \
  Percolator.Conditional.Program Percolator.Conditional.dispatch \
  -o build/conditional-gated.so --require-read-bounds
```

### Reference models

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
  python3 -B -m unittest -v test_auction test_escrows test_relative_veto test_sensitivity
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

One account
cannot buy and sell in the same book, but the program cannot identify
common control across different accounts. Order accounts must remain
available for permissionless posting. The study gives no end-to-end
incentive guarantee and has no live deployment. PR 11 verification
applies to its own entry.
