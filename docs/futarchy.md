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

The 392-byte configuration retains Reward's first 336 bytes, then three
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

Between auctions, after all fees have been collected and no new ones can
arrive, the largest possible USDC reserve is

```
matched + floor(rollover / 2)
```

Each unit matched requires one unit for the seller and one for the pool.
In integer arithmetic compare `rollover / 2` to `goal - matched` only when
`matched < goal`. Exclude unpaid receipts. This is an upper bound, not a
promise that bids will arrive. See the `fundingCapacity` and `closedShortfall`
proofs in the [settlement model](../Percolator/Futarchy/Proofs/FeeAuction.lean).

After Core closes, supply the original market address to open a round with
carry alone. In the signed example, the LP starts with 2,500 quote atoms and
5,000 remain free. The next auction can finish a 3,600-atom goal. With a goal
of three and only four free atoms at the outset, even perfect fills can match
only two. The LP remains inactive and sellers can still collect their payments.

## Limits and verification

The mechanism needs fees, willing sellers and callers to advance auctions.
If the market stops producing fees below the goal, the pool can remain
unfunded indefinitely. A single remaining quote atom cannot fund both sides.
There is no early release, sweep of incomplete liquidity or selected recipient
for residual insurance or buffer. This change does not guarantee market closure.

From a checkout with the pinned toolchain and upstream certified Core,
Insurance and Incentives builds in `build/` (see
[`build-and-test.sh`](../scripts/build-and-test.sh)), run the focused checks.

```sh
lake build --wfail Percolator.FutarchyModule Percolator.Verify.ImplCheck.Futarchy \
  Percolator.Futarchy.Proofs.FeeAuction Percolator.Futarchy.Proofs.DispatchArity \
  Percolator.Futarchy.Proofs.DispatchBounds Percolator.Verify.FutarchyGovernanceBridge
lake build lean-svm:lean-svm
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake env "$compiler" build Percolator.FutarchyModule Percolator.Futarchy.Timed.dispatch \
  -o build/futarchy.so --certify
python3 -m pip install solders==0.29.0
python3 -B scripts/test_fee_auctions.py --build build -v
```

The tests check the upstream binaries against the repository's recorded hashes.
The arithmetic results in [FeeAuction](../Percolator/Futarchy/Proofs/FeeAuction.lean)
refer to a natural-number model of settlement. They do not prove refinement
of the executable handlers or SPL transfers. The dispatch proofs concern
source-level account counts and guarded reads. Compiler certification and
the optional optimized-IR read-bounds check are separate obligations.

### Checking optimized reads

After building `build/futarchy.so`, run the release check from the repository root.

```sh
bash scripts/check_futarchy_read_bounds.sh build
```

The command rebuilds the program with the pinned strict compiler, compares
every ELF byte, searches up to 32 slots and requires the original
`checkDataLenBounds` to accept the certificate. `timedMinimumSlots` establishes
the two-slot minimum for successful source instructions, with opcode 0 as
the witness. The search limit is not an assumption that every call supplies
32 accounts. Failed or malformed calls are not covered by that theorem.

| Exit | Meaning |
| --- | --- |
| 0 | Exact ELF with an accepted bounds certificate and a compatible minimum |
| 1 | Artifact mismatch or invocation error |
| 2 | No accepted certificate. Keep release blocked. |

Build failures also stop the command. A missing certificate is inconclusive
about the safety of individual reads. The diagnostic walk reports the first
obligation it cannot discharge. Counts of unmodelled instructions include
blocks that may be unreachable. Neither can authorize a release. The
[upstream soundness theorem](https://github.com/aeyakovenko/lean-svm/blob/8393f43f591e5caf7a0b4e68725d0d231bc7bc44/LeanSVM/Compiler/DataLenBoundsSound.lean)
also requires a valid serialized input and a bounded CPI host.

The fork's test workflow verifies that the same tool accepts the strict
TestMatcher binary and rejects a mismatched one. It reports the actual
futarchy result separately. A passing test workflow alone does not clear
the release check.
