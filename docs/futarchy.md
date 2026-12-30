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
  Percolator.Verify.FutarchyProjection Percolator.Verify.FutarchyFrontBridge \
  Percolator.Verify.FutarchyReturnIR Percolator.Verify.CpiBoundsResize \
  Percolator.Verify.CpiBoundsPda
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
exhausts the 30 production rows. Twenty-two are proved without a separate
CPI frame premise. These include [spot swaps](../Percolator/Verify/FutarchyMarketFrames.lean)
(7, 8), [fee sweeps](../Percolator/Verify/FutarchySweeps.lean) (9, 10),
[auction bids](../Percolator/Verify/FutarchyBidFrames.lean) (25),
[settlement](../Percolator/Verify/FutarchySeedFramesAward.lean) (26),
[receipt payouts](../Percolator/Verify/FutarchyRewardFrames.lean) (27) and
[retirement](../Percolator/Verify/FutarchySeedFrames.lean) (29). The
retirement proof covers both a burn and a zero balance.

The other eight still need evidence. `projectsCallsOfLinks` accepts
preservation across the full instruction, or the more specific evidence
below where available.

| Instructions | Remaining evidence |
| --- | --- |
| 3, 4, 5 | [Claims](../Percolator/Verify/FutarchyClaimFrames.lean) needs the intermediate states of the SPL calls to satisfy `ClaimLinks`. |
| 13, 14 | [LP redemptions](../Percolator/Verify/FutarchyMarketFramesRedeem.lean) need a host link between the signed self-call, the committed nested redemption and its SPL calls. |
| 15 | A preservation proof for the full exchange instruction, including nested trades. |
| 24 | [Opening an auction](../Percolator/Verify/FutarchySeedFramesRound.lean) needs a separate frame only if a nonzero claim can target this same program. |
| 28 | [Activation](../Percolator/Verify/FutarchySeedFramesActivation.lean) needs the second payment linked to the state after the first. |

* `proposalUsedOnce` rules out using a proposal number twice under the
  same Incentives configuration, even across different supported actions,
  account reaping or intervening transactions. The general result depends
  on `ProjectsCalls`, reduced to `CpiFrames` by `projectsCallsOfCpiFrames`.
* `proposalUsedOnceOnTrace` uses a finite check instead. Every relevant
  committed instruction, starting at deployment, must be linked to its
  real pre-state, account list and post-state by the recorded history.
  A writable realm or proposal on either side fails the check, even if
  the account was left unchanged. Read-only keys use the commit rule.
* The commands above replay this same predicate against writable accounts
  from signed LiteSVM tests. The exporter uses compiled transaction
  permissions and accepts one observed instruction per transaction, plus
  compute budget instructions. It records only successful calls. The Lean
  reader requires at least one committed frame for each of the eight
  remaining opcodes and retains 7, 8, 9, 10, 25, 26, 27 and 29 as regression
  controls.
  It also checks that removing a realm or introducing a proposal fails.
  A replay checks the captured pairs. It cannot establish the completeness
  of an arbitrary exported history or discharge `CpiFrames` universally.

### Checking optimized reads

After building `build/futarchy.so`, run the release check from the repository root.

```sh
bash scripts/check_futarchy_read_bounds.sh build
```

The command rebuilds the program with the pinned strict compiler and compares
every ELF byte. It checks the optimized program produced by that same invocation.

1. [The walk](../Percolator/Verify/FutarchyWalkIR.lean) covers the account
   count, markers, lengths, padded strides, loop and instruction length.
   It uses the serialized layout with intact full account headers and
   instruction framing. It does not cover compact duplicate-account entries.
2. [The dispatcher](../Percolator/Verify/FutarchyFrontIR.lean) covers the
   opcode byte, every comparison, empty and unknown instructions, the tagged
   call selected and both count checks for each helper. The
   [bridge](../Percolator/Verify/FutarchyFrontBridge.lean) compares all
   constants with the declared source counts. A successful count check
   stops at the first body block. [The return proof](../Percolator/Verify/FutarchyReturnIR.lean)
   checks the dispatcher's continuation for each tagged result and follows
   both account-count errors through return. Offset, branch, count and
   return-code mutations must each be rejected.
3. The release check still searches up to 32 slots and requires the original
   `checkDataLenBounds` to accept the certificate. `timedMinimumSlots`
   establishes a two-slot minimum for successful source instructions with
   opcode 0 as the witness. This does not assume 32 accounts per call or
   cover malformed inputs.

[The obstruction theorem](../Percolator/Verify/FutarchyPinnedIR.lean)
uses the pinned checker's cursor invariant. For a valid serialized input
selecting a helper with CPI, the verified path reaches the tagged call.
The checker requires a contract there and forbids such a contract for
that helper. The replay tests opcode 3 as a witness to the dispatcher
shape. The argument applies at any search depth for certificates covering
such an input. This explains a limitation of the checker without implying
that any of these reads is invalid.

### Nested calls and live account lengths

The fork's [additional checker](../Percolator/Verify/CpiBounds.lean) accepts
ranked contracts for ordinary and tagged helpers that can issue CPI. It
checks the bodies, drops old length facts and their aliases on return,
and treats the returned registers as unknown. The compiler pin is unchanged.
The [soundness proof](../Percolator/Verify/CpiBoundsSound.lean) uses the
pinned IR semantics. For an accepted certificate, a valid entry state and
a host respecting reserved account capacities, `sound` gives
`StmtAccessInBounds` at every reachable cursor, including those in callees.
This predicate covers the accesses modelled by lean-svm. It does not
establish bounds for arbitrary host reads of PDA seeds or other buffers.

[Checker tests](../Percolator/Verify/CpiBoundsExamples.lean) reject stale
lengths, a one-byte overrun, missing contracts and invalid ranks.
[A nested execution](../Percolator/Verify/CpiBoundsResize.lean) uses a
resizing host in Lean. The account shrinks from 165 to 100 bytes. The caller
reloads its size and checks the new bound before the next data load.

For each direct CPI that ends a block, the command separately tries to
check its continuation from the terminator, with no inherited register
or length facts. `siteSound` checks the exact block and terminal syscall, then
uses `afterCpi` to prove the bound after the host returns, given live bounds,
stack and rodata conditions and a bounded host. Both outgoing edges must be
checked. The count is by static call site and excludes the call itself and
the return path in the caller.
The control adds an unbounded load after the burn in op 29 and must fail.

Twelve sites pass this check. For the other eight the
[span checker](../Percolator/Verify/CpiBoundsSpans.lean) tracks how many
bytes remain accessible from each register regardless of account lengths.
It follows both branches, block parameters, nested calls and scratch
allocations. Unknown loads yield no pointer facts. The only exception is
the four pointers read from the transfer argument vector, which require
separate evidence. Search fuel bounds the checker. Exhaustion rejects.

The [entry contracts](../Percolator/Verify/CpiBoundsLayout.lean) refer to
specific serialized slot bases, their public keys and the program id. They
apply to `activate` (block 192), `exchange` (658 and 676), `redeem` (192 and
207), `merge` (198 and 213) and `split` (198). Each result marked
`CONDITIONAL` requires the real register addresses at that site, room for
allocations and the indicated vector entries. `originsOfLayout` relates the
last two conditions to allocation reachability, counter preservation and
slot membership. The replay rejects an eight-byte load at header offset
81 after `split` and checks that erasing the input facts fails. These tests
do not establish the missing correspondence to the preceding execution.

[The allocation proof](../Percolator/Verify/CpiBoundsAlloc.lean) connects
the pinned frame and allocation checks to the actual address returned by
`alloc`. For a reachable allocation with a validated refinement, an initially
zero counter and counter preservation outside allocations, `arenaSlice`
proves that an in-range access through this pointer stays below account
memory. The proof does not treat temporary buffers as frame pointers.

[The PDA checker](../Percolator/Verify/CpiBoundsPda.lean) is an independent
predicate on actual syscall arguments and memory. It checks the seed table,
the public key, the program id and result buffers. For a stored bump at data
offset 4, the live length must be at least five. A search uses four seeds
and writes the bump into the temporary buffer. `bumpBoundary` exercises
both paths. `atCall` proves the account bounds for a matching request under
live bounds. The static inventory of 14 create and five search sites does
not show that all executions at these sites meet this predicate.

The pinned whole-entry search still loses pointer information between
`skipAccounts` and `nextCursor`. The new search also needs a whole-entry
certificate. Remaining obligations include linking uses to their allocated
buffers, proving counter preservation for this program, checking PDA seed
reads and covering the remaining handler paths.
The separate checks above cannot clear the pinned release check.

| Exit | Meaning |
| --- | --- |
| 0 | Exact ELF with an accepted bounds certificate and a compatible minimum |
| 1 | Artifact mismatch, failed structural check, failed control or invocation error |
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
