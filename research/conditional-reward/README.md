# Conditional Reward without a spot pool

This is an offline experiment on the fork. It starts at the snapshot of
[PR 11](https://github.com/SrMessiSOL/percolator-lean/pull/11) at
[613b0e4d](https://github.com/SrMessiSOL/percolator-lean/commit/613b0e4d8b32400baeddd7a69398986c7218c26e).
All production code from that snapshot is still present. Nothing routes
funds through the experiment. The only changes are in this directory and
[its fork-only workflow](../../.github/workflows/conditional-reward.yml).

**Finding.** The protocol can fund capped purchases and a potential veto
without owning a permanent LP. It cannot create a bilateral conditional
price by funding the seller side alone. Eligible-order fees make a change
between two valid, unique prices costly at a positive rate. A transition
from a valid price to missing evidence can still be free of protocol fees.
This is particularly consequential for vetoes. Keep the experiment separate
from the deployable path.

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

The candidate prices maximize M subject to a positive depth requirement.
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

The simulator requires an explicit rounding trial. On a losing order for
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

A veto can reach valid prices but miss delivery. Two explicit expiry
trials compare refunding all principal and fees with settling trades while
leaving the scheduled change in force. Neither can revoke late. The model
requires an explicit experiment choice for an outstanding veto at expiry.
No late-trade policy is selected.

## 4. Missing evidence and ties

For each scheduled interval the same slot weight applies to PASS and
FAIL. The decision compares the two time-weighted averages, truncating
each at the configured precision. Equal valid averages fail under the
strict comparison used by [Resolve](../../Percolator/Futarchy/Impl/Resolve.lean).
The auction trial does not replicate the spot oracle's clamped accumulator.

An absent side, a missing interval or inadequate peer depth voids the
whole trial, including earlier batches. All trader deposits return,
the protocol spends nothing, no fees are retained and no COIN burns.
A void proposal cannot authorize an action. A void veto does not revoke it.

Two different treatments of multiple maximizing ticks remain under study.

| Peer clearing possibilities | Unique-price trial | Range trial |
| --- | --- | --- |
| PASS 5–7, FAIL 4 | Void and refund | PASS at every clearing price |
| PASS 5–7, FAIL 6 | Void and refund | Indeterminate |
| PASS 5–7, FAIL 8 | Void and refund | FAIL at every clearing price |

The range trial compares the lowest and highest possible weighted averages.
It cannot assign specific transfer prices or fee amounts when multiple
prices agree on a direction. For example, the same single traded lot can
owe 5, 6 or 7 quote atoms although every price beats 4. The range trial
never authorizes settlement. The simulator
can settle only the explicitly named unique-price experiment. Neither
treatment is adopted as a protocol rule.

**Open issue for vetoes.** In the concrete test a veto has approval bids
of one at 6 and one at 4, with one ask at 6. Its rejection book crosses one
at 5. The veto would pass 6 to 5. Adding one approval ask at 4 makes ticks
4, 5 and 6 tie for maximum volume. Both rules lose the decisive evidence.
If an inconclusive round receives full refunds, this change costs no
protocol fee and the scheduled action survives. Posting collateral, waiting
and transaction costs remain. Increasing the rate on valid rounds alone
cannot repair this case.

[Sensitivity.lean](Sensitivity.lean) also gives a diagnostic independent
of addresses. After deleting up to K lots per book per interval, a new
maximizer must have been within K lots of the original peak. A peak of at
least minimum depth plus K preserves depth. A lead of more than K over
every other tick preserves uniqueness. Strict separation of the two
weighted price ranges preserves direction in exact arithmetic. With
finite precision the two rounded bounds must still separate. A wider
range can preserve direction while a unique-price session still voids.
The diagnostic does not impose a K threshold or protect against arbitrary
replacement orders.

## 5. Verification boundary and reproduction

| Evidence | Coverage |
| --- | --- |
| [Budget.lean](Budget.lean) | Aggregate funding of both exclusive plans, cumulative spend, old claims, veto isolation, conservation of both assets, terminal closure and full release. |
| [Claims.lean](Claims.lean) | Proposal-bound credits, conservation after withdrawal and no second claim given distinct pending owners. |
| [Fee.lean](Fee.lean) and [Link.lean](Link.lean) | Necessary eligible exposure when a price changes between unique ticks, positive proportional payment, coverage under splitting, additional fee escrow. |
| [auction.py](auction.py) and [the executable tests](test_auction.py) | Price-time order with submitted order as queue position, integer fills, fees, collateral, user proceeds, refunds, burn and carry. This priority is a simulation fixture. |
| [Veto tests](test_escrows.py) | Immutable budgets and schedules, no new income, identity, expiry, timing and missing evidence. |
| [Sensitivity tests](test_sensitivity.py) | 729 books, 19,143 deletion profiles up to three lots and 108 paired profiles covering 162 maximizing price combinations. |

Of the 19,143 small-book deletion profiles, 692 change one unique price
to another. Each such change removes eligible crossed volume. Of the
profiles, 4,064 meet the depth bound and 510 meet the singleton bound.
These are exhaustive counts on the specified toy grid. They are not
estimates of real participation, price accuracy or veto reliability.

From the root of this fork, the lightweight checks use Python 3.10 or newer
and the repository's pinned Lean.

```sh
cd research/conditional-reward
python3 -B -m unittest discover -v
export LEAN_PATH="$PWD"
for f in *.lean; do
  if [ "$f" != Bridge.lean ] && [ "$f" != Link.lean ]; then
    lean -DwarningAsError=true -o "${f%.lean}.olean" "$f" || exit 1
  fi
done
lean -DwarningAsError=true Link.lean
```

The direct comparison uses the locked lean-svm checkout. From the repository root run

```sh
lake build Percolator.Reward.Proofs.SettleEpochChecks
(cd research/conditional-reward && lean -DwarningAsError=true -o Cap.olean Cap.lean)
lake env bash -c 'export LEAN_PATH="$PWD/research/conditional-reward:$LEAN_PATH"; lean -DwarningAsError=true research/conditional-reward/Bridge.lean'
```

[Link.lean](Link.lean) directly relates the implemented Lean reference price
to the sum of rounded-up per-order fees for a removed group. The group is
written as a prefix of the book. Ineligible orders contribute zero.

These are composable mathematical results and executable examples.
The theorems do not prove a refinement from Python to Lean or from matching
to authenticated Solana transfers. The prototype excludes a single account
trading both directions in one book. It cannot identify common control
across accounts. No on-chain handler, overflow-safe implementation, order
data availability mechanism, custody adapter, deployment, read-bound
certificate or end-to-end incentive guarantee is claimed. Existing PR 11
verification applies to its own implementation.
