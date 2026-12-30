# Fee-funded spot liquidity for futarchy

This is an experimental program for new markets on the fork. The single entry
`Percolator.Futarchy.Timed.dispatch` combines the decision markets and a variant
of Reward. Core, Insurance, Incentives, the standalone Reward program and the
upstream release manifest stay unchanged. There is no Genesis allocation.
Incentives can issue the first COIN from a supply of zero. Holders choose
whether to offer it in a Reward auction.

## Funding rule

All amounts are integer token atoms. The configurable minimum measures the
**USDC reserve of the pool alone**. For a six-decimal mint, 1,000 USDC is
1,000,000,000 atoms. The minimum is positive and fixed when the pool is bound.

1. Collect the Core fees owed to the Reward authority and add the previous
   rollover. This amount excludes insurance, buffer, user balances, outstanding
   bidder claims and previously matched liquidity. Apply the opening batch
   threshold to this total.
2. While below the goal, make at most half the available amount (rounded down)
   available to Reward as the bidding pot. The other half backs the match.
   Reward's own cap and virtual bids still apply. This is a cap on the purchase
   budget, so the reserved half need not all enter the LP.
3. At settlement, let `P` be the aggregate quote liability calculated by Reward
   and `B` the COIN tendered. Record `P` for bidders, pair another `P` with
   all `B` for the pool, and carry `available - 2 * P`. An empty auction
   carries everything forward. Each receipt still rounds down independently.
   Residual claim rounding stays reserved.
4. The minimum is a floor. The first auction that reaches or exceeds it contributes in full, with no partial fill or split burn.
   From the next auction, 100% of available fees and carry go to Reward's
   ordinary buyback budget. All COIN tendered in those auctions burns at
   settlement, even if nobody has called activation yet. Unspent USDC rolls
   over under Reward's rules.
5. Anyone can activate once. Both transfers to the bound pool vaults occur in
   one instruction. Activation checks that pending claims, any current pot
   and rollover remain covered. The opening price in quote atoms per COIN atom
   is the sum of matched payments divided by the sum of COIN acquired. Scale
   by the two mint decimals for display. Donations do not set the price.

For example, with a 6,000-atom target these are the amounts in the first VM test.

| Auction | New fees | Carry in | Pot | Bidder liability | COIN offered | LP quote to date | Carry out | COIN burned |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 10,000 | 0 | 5,000 | 2,500 | 5,000 | 2,500 | 5,000 | 0 |
| 2 | 7,000 | 5,000 | 6,000 | 4,000 | 12,000 | 6,500 | 4,000 | 0 |
| 3 | 2,000 | 4,000 | 6,000 | 3,000 | 12,000 | 6,500 | 3,000 | 12,000 |

The pool starts with 17,000 COIN atoms and 6,500 USDC atoms. Its PDA owns the
vaults. There are no transferable LP shares and no instruction to withdraw the
principal. Spot trading fees use the separate, pre-bound treasury accounts.
The 100% buyback rule concerns the fees Core assigns to Reward.

## Wiring a market

Use the same program ID for the auction and futarchy instructions. Before
creating the Core market derive the Reward authority from `["rewm", config]`
under that ID and name it as the market's reward recipient. An existing
market pointing at a different recipient cannot be redirected by this program.
Create classic SPL vaults under that authority and the spot vaults under
`["FSPT", pool]`. Bind the correct COIN and USDC mints and DAO at setup.
The program checks mint identities against the configuration. Neither wrapped
SOL nor Token-2022 is supported by this pool.

The 392-byte configuration uses Reward's first 336 bytes (reserved byte 6 is
the retirement flag), then three
little-endian u64s (goal, cumulative matched USDC, cumulative acquired COIN)
and the 32-byte pool key. A standalone 336-byte configuration cannot be reused.
The pool is 736 bytes. The epoch and receipt formats remain 96 and 120 bytes.
See [the signed test](../scripts/test_fee_auctions.py) for account order and flags.

| Opcode | Action | Data after the opcode |
| --- | --- | --- |
| 23 | Create Reward configuration | epoch slots, minimum batch, initial rate, minimum rate |
| 6 | Bind the pool before the first auction | spot fee bps, minimum decision base, minimum decision quote, LP quote goal |
| 24 | Collect fees and open an auction | none |
| 25 | Offer COIN | amount |
| 26 | Settle after the deadline | none |
| 27 | Claim quote and close receipt | none |
| 28 | Activate the funded pool | none |
| 29 | Retire an unreachable pool and burn its recorded COIN | none |

Each numeric argument is a little-endian u64. Binding requires the signatures
of the pool, DAO and configuration. The waiting marker `FUND` disallows spot
trading and proposals against the pool. Successful activation switches it to
`FSPT`. A live decision uses the existing conditional accounting. It requires
half of each spot reserve, rounded down, to be positive and meet its own
minimum. The LP quote goal alone cannot guarantee sufficient COIN for a vote.

## What happens if Core closes first?

Core resolution and account closure are distinct. An open auction still settles
normally. Even after resolution, the last positive PnL payment may release
additional rewards through Core's `handOn` rules. Collect the final accrued
fees before closing Core. Closing the account requires empty Core balances.
It does not cancel Reward receipts, return the COIN to sellers or activate the LP.

Finish the current auction first. While the original market is active or
has positive PnL left to pay, the program refuses retirement. Once the
original market is gone, or resolved with no outstanding positive PnL,
compute the upper bound between auctions in quote atoms.

```
maximum = matched + floor((rollover + final fees still in Core) / 2)
```

Each unit matched needs one for the seller and one for the pool. Count
remaining Core fees once. Exclude all seller liabilities, including rounding
dust. The program compares half the free balance to the outstanding gap.
If the maximum equals or exceeds the goal, op 29 fails. Continue normal
auctions, even after Core closes, by supplying the original market address.
The entire crossing auction counts. The bound cannot guarantee bidders.

If the maximum is strictly below the goal, op 24 refuses another matched
auction. Anyone can submit op 29 once. It burns exactly the recorded COIN
via SPL, transfers no USDC, adds the matched USDC to rollover, clears both
LP counters and permanently changes `FUND` to `VOID`. It preserves the
original goal and pool binding. Unsolicited tokens, insurance, buffer and
unpaid receipts stay separate. The next op 24 collects any final fees
and runs ordinary Reward buybacks with the full free balance. If that
balance is zero there is nothing to auction. Each subsequent settlement
burns all offered COIN and carries unused USDC forward.

For example, 2,500 matched plus 5,000 carry and 2,000 uncollected can
reach a goal of 6,000. With a goal of 6,001 the pool retires. The next
buyback has 9,500 available regardless of when sellers collect their claims.

Op 29 takes the Reward configuration (writable), COIN escrow (writable),
DEX, original market, Reward authority, COIN mint (writable), bound pool
(writable), USDC vault, classic SPL Token program and Core program, in order.
No recipient or price is supplied.

## Execute a decision and veto a scheduled change

Use the Futarchy program and realm as the Incentives governance authority.
The same pool can back successive decisions once the winning assets are
redeemed and the pool is released. Sealing observations alone cannot authorize
a change. Settle the proposal with op 0, then submit its action to Incentives.
The payer funds any required accounts. An approved change becomes effective
at its scheduled epoch without a second vote.

| Action | Proposal kind | Schedule in Incentives | Revoke in Incentives |
| --- | ---: | ---: | ---: |
| Add a target | 0 | 9 | 11 |
| Change a target's weight | 1 | 12 | 10 |
| Change the emission rate | 2 | 4 | 8 |

A veto is a new decision (kind 3) in the same realm, naming the exact
proposal address and number. A winning veto before scheduling can cancel
the approval with op 1 alone. For a scheduled action, submit Futarchy op 1
and the matching Incentives revocation **in one transaction**. The latter
checks that the activation epoch has not started. A late attempt then rolls
back both writes. Op 1 alone checks the winning veto and proposal identity
but cannot undo an Incentives change or enforce its activation deadline.
For an added target, rent returns to its original payer.

[The unsigned client](../scripts/futarchy_execution.py) derives the action
and PDAs from the original proposal. Use trusted program IDs and accounts.
The on-chain programs enforce authorization. Sign each message with a fresh
blockhash and send it only when its prerequisite decision has passed.

```python
from solders.message import Message
from scripts.futarchy_execution import IncentiveChange

change = IncentiveChange(futarchy_id, incentives_id, config, proposal, proposal_bytes)
schedule = Message([change.apply_instruction(rent_payer)], fee_payer)
# After a winning veto of a pending action
revoke = change.veto_message(veto_proposal, fee_payer, rent_payer=rent_payer)
```

The signed tests choose a voting period of 80 slots, 32 slots per epoch
and a delay of five epochs. Even scheduling at the end of an epoch leaves
at least 128 slots for a vote and one epoch of margin. These are fixture
values. Incentives retains its own configured delay. A deployment must
allow enough time to launch, settle and deliver the veto.

## Limits and verification

The mechanism needs fees, willing sellers and callers to advance auctions.
Inactivity alone never proves a shortfall. There is no timeout, sweep to a
third party or new destination for insurance or buffer. Residual reserves
can still prevent closure of the Core account.

From a checkout with the pinned toolchain and upstream certified Core,
Insurance and Incentives builds in `build/` (see
[`build-and-test.sh`](../scripts/build-and-test.sh)), run the focused checks.

```sh
lake build --wfail Percolator.FutarchyModule Percolator.Verify.ImplCheck.Futarchy \
  Percolator.Futarchy.Proofs.FeeAuction Percolator.Futarchy.Proofs.DispatchArity \
  Percolator.Futarchy.Proofs.DispatchBounds Percolator.Futarchy.Proofs.Shortfall \
  Percolator.Verify.FutarchyProjection
lake build lean-svm:lean-svm
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake env "$compiler" build Percolator.FutarchyModule Percolator.Futarchy.Timed.dispatch \
  -o build/futarchy.so --certify
python3 -m pip install solders==0.29.0
export FUTARCHY_FRAMES=build/futarchy-frames.jsonl
: > "$FUTARCHY_FRAMES"
python3 -B scripts/test_fee_auctions.py --build build -v
python3 -B scripts/test_futarchy_execution.py --build build -v
lake env lean -DwarningAsError=true --run scripts/FutarchyFrameReplay.lean "$FUTARCHY_FRAMES"
```

The tests check the upstream binaries against the repository's recorded hashes.
[FeeAuction](../Percolator/Futarchy/Proofs/FeeAuction.lean) proves accounting
in natural numbers. [Shortfall](../Percolator/Futarchy/Proofs/Shortfall.lean)
relates the checked 64-bit calculation for op 29 to that model, including
overflow, the strict funding inequality and coverage of pending receipts.
It also checks the requested writes and burn call, the activation balances
and the return to Reward auction opening and settlement. These are handler-level properties.
Input acquisition, an external program executing a burn, and final
transaction commitment require separate evidence.

### Proposal histories and vetoes

The proof reads actual writes for realm creation (20), proposal creation
(21), resolution (0) and veto (1). The [projection](../Percolator/Verify/FutarchyProjection.lean)
covers all 30 production rows. Every other successful instruction preserves
the projected proposal ledger and its funding invariant. The proof includes
the following calls.

| Opcodes | Evidence from the actual execution |
| --- | --- |
| 3, 4, 5 | [Split, merge and redemption](../Percolator/Verify/FutarchyClaimFrames.lean) follow the transfer and both mint or burn calls in execution order. |
| 7, 8, 9, 10 | [Spot swaps](../Percolator/Verify/FutarchyMarketFrames.lean) and [fee sweeps](../Percolator/Verify/FutarchySweeps.lean) track the transferred tokens and other accounts. |
| 13, 14 | Both [LP redemptions](../Percolator/Verify/FutarchyMarketFramesRedeem.lean) enter the deployed claim handler and propagate its writeback. |
| 15 | The [coupled swap](../Percolator/Verify/FutarchyLiveExchange.lean) receives tokens, merges matching claims, splits the shortfall and pays the trader. Each zero-quantity claim runs the read-only receipt. |
| 24 | [Auction opening](../Percolator/Verify/FutarchySeedFramesRound.lean) excludes a nonzero fee claim to this program by the dispatcher's account-count check. |
| 25, 26, 27 | [Bids](../Percolator/Verify/FutarchyBidFrames.lean), [settlement](../Percolator/Verify/FutarchySeedFramesAward.lean) and [receipt payouts](../Percolator/Verify/FutarchyRewardFrames.lean) preserve the proposal ledger. |
| 28, 29 | [Activation](../Percolator/Verify/FutarchySeedFramesActivation.lean) follows both transfers into the pool. [Retirement](../Percolator/Verify/FutarchySeedFrames.lean) covers a burn and a zero balance. |

`projectsOnDeployed` uses lean-svm's `EntryStepWhere` with `Deployed` for
the program's own address. A successful self-call runs the installed
`Timed.dispatch` with the supplied accounts and returns its writes. This
is the same deployment contract used for Reward's calls to Core. Plain
`EntryStep` allows an abstract host to answer a self-call independently
of the installed program.

[`DeployedReach` and `DeployedJoined`](../Percolator/Verify/FutarchyDeployedHistory.lean)
retain that premise from the initial state through the interleaved
Incentives and governance history. `proposalUsedOnceDeployed` rules out
two successful uses of the same proposal number for the same Incentives
configuration. The two actions can differ and records can be reaped
between them. The result requires no per-opcode frame premise or trace
export. It does not guarantee any proposal passes, gets executed or
receives a timely veto.

The signed LiteSVM tests separately replay 16 opcodes against
`checkSnapshot`. The exporter derives writable permissions from each
committed transaction and allows one observed instruction plus compute
budget instructions. Replay rejects a writable governance record on
either side of a captured pair, including insertion or removal. It is a
regression check on the sample.

### Compiler checks

The fork uses the same pinned lean-svm build and `--certify` as Governance,
Reward and Incentives. `TimedChecksInside` concerns the DSL reading stages.
Neither check establishes all memory bounds of the compiled program.
The experimental work on optimized IR is kept separately on
[research/futarchy-read-bounds](https://github.com/SrMessiSOL/percolator-lean/tree/research/futarchy-read-bounds).
