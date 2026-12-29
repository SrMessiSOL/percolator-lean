# Genesis and bonded proposals

The development entry point is `Percolator.Futarchy.Genesis.dispatch`. It reuses the
[slot-based market](futarchy-live.md) under one program ID. Its opcodes 6 and 11
replace both unguarded entry points. The other standalone binaries are test targets.
Existing 160-byte decisions need a fresh deployment or a migration before using
this layout. No production migration or on-chain upgrade is included.

## What participants sign

Before the first deposit, inspect the realm, program IDs, mints, both reserve
pools, calendar and vault authorities. The DAO signs the book. It chooses
the external programs. A valid address under an arbitrary program ID does
not attest to the code deployed there. Use the pinned programs for tests.

| Account | Bytes | Purpose |
| --- | ---: | --- |
| GGEN | 536 | Initial supply, remaining claims, nominal capital, votes, windows, winner, mints and account bindings |
| GBAL | 200 | One ballot per book and signer, with two reserve amounts and receipt addresses |
| GPLN | 192 | Exact allocation sum, LP allotment, support, admission and fee in basis points, quote target, emissions settings |
| GROW | 80 | One immutable allocation and its claimed flag |
| FLCK | 144 | One sponsor's refundable COIN ticket for one decision |
| FDEC | 168 | Timed decision with aggregate locked COIN at byte 160 |

All amounts are integer token atoms. All times are Solana slots. Each row
below names the handler in [the combined entry](../Percolator/FutarchyGenesisModule.lean).
Account order is defined by the corresponding Lean `accounts` declaration.

| Op | Handler | Effect |
| --- | --- | --- |
| 20, 23 | openRealm, beginGenesis | Bind the governance realm, the whole initial COIN supply held in the Genesis vault, the Incentives mint PDA and the two INSP pools for the same market |
| 24, 25 | submitPlan, allocate | Set the terms and append signed positive allocations, including a single allocation for the LP. The last row must bring the sum to exactly the initial supply |
| 26, 27 | registerBallot, fund | Create the canonical ballot PDA, transfer quote and deposit into Insurance or Buffer in the same transaction as voting credit |
| 28, 29 | back, retract | Use the full nominal balance across both pools. Retract before changing plans or depositing again |
| 30 | elect | Confirm the winning plan during the confirmation window. Anyone can submit it |
| 31, 32 | claimCoin, expire | Pay one row once or burn the unclaimed remainder after the deadline |
| 6 | install | Require the winning LP row to be claimed, the elected fee and both reserves at or above the elected amounts |
| 16, 21, 17 | configure, propose, issue | Configure the clock, submit a governance action and create its decision |
| 34, 35 | lock, unlock | Deposit or fully refund an individual support ticket |
| 11 | activate | Check the aggregate threshold and start the existing half-reserve PASS/FAIL market atomically |
| 36–39 | request, withdraw, forfeit, cancelExit | Use the Insurance withdrawal queue and the remaining value of each receipt |

## Vote and exit boundaries

Let the start be `s`, deposit width `w`, vote delay `d ≥ w` and claim duration
`c`. Deposits run in `[s, s+w)`. Vote changes stop at `s+d`. Confirmation
runs in `[s+d, s+d+w)`. The rules use integer comparisons equivalent to
`2 × voted > principal` and `2 × support > voted`. At 100 of 200 deposited
USDC, turnout fails. With 101 voting, a plan backed by 51 wins.

Each deposited USDC has equal voting weight across both pools even when
its current redemption value changes. Risk starts at deposit. Before close,
withdrawals require a zero vote. After close the book keeps its denominator
and tallies. A voter or abstainer can exit after confirmation or after the
confirmation window expires. Insurance still applies its own queue, share
valuation and cooldown. An unsuccessful election creates no claim rights.

The [Rust vote](https://github.com/aeyakovenko/percolator-meta/blob/main/genesis-vote/src/lib.rs)
permits a late retraction. Here both vote instructions reject at the closing
slot. A later exit consumes the receipt while preserving voting weight and
support. If the confirmation window elapses without a winner, no plan can
spend the initial COIN and the claim deadline never starts.

## Claims and admission

A winning plan fixes recipients and exact amounts. LP payment is permissionless
to the designated pool vault. Other claims require the named recipient to
sign for an account they own. Claims run until, and exclude, the confirmation
slot plus `c` (saturating at the largest slot). Expiry burns only the tracked
remainder. Later transfers to the vault and future emissions are outside this
calculation. Anyone can submit expiry.

The book verifies the `incm` authority for the named distributor. The plan
records the future reward curve and the insurance and buffer weights.
Activating that elected configuration in Incentives is a separate integration.
This entry does not control initialization of that distributor. The tests
provide the initial quote reserve independently. Connecting a stream of
settled Core surplus is also separate from the elected LP funding check.

Proposal creation and admission are separate. A holder can register support
after the decision exists. Only activation checks the aggregate threshold,
so a proposal below it cannot use the pool. The end slot still comes from
proposal creation. Time spent gathering support shortens the trading window.

Multiple holders can back a proposal. The required amount is
`ceil(live supply × elected bps / 10,000)` at activation. Tickets can be
withdrawn while awaiting liquidity. Once the decision has the pool, a ticket
remains locked through expiry until the recorded PASS or FAIL. Each owner
can recover the full quantity exactly once. Settlement and release of the
LP use the existing slot TWAP rules, including FAIL for missing observations.

## What the tests establish

The [history promises](../Percolator/Futarchy/Audit/GenesisHistory.lean)
and [proofs](../Percolator/Futarchy/Proofs/GenesisHistory.lean) link successful
handler computations. Two disjoint groups cannot both win with the same
turnout. The elected allocations equal payments plus the amount due for
burn. For each decision, total deposits equal refunds plus the outstanding
balance. The launch check applies the rounding rule to that balance once.
These statements assume the indicated inputs belong to the same sequence.

The [signed transaction suite](../scripts/test_futarchy_genesis.py) includes
the following boundary cases. Values are test inputs measured in token atoms.

| Scenario | Expected result |
| --- | --- |
| 100,000 votes from 200,000 deposited, or a 50/50 split | No winner. Both depositors can exit once confirmation expires. |
| 100,001 votes from 200,000 deposited, with 50,001 for one plan | The winner can be confirmed in the last allowed slot. Later exits preserve both tallies. |
| 100,000 in Buffer, 99,999 in Insurance, a 50,000 loss before voting | The Buffer depositor keeps 100,000 votes. The first receipt has 99,000 shares and redeems for 49,500. |
| 10,000,003 outstanding COIN and a 100 bps threshold | 100,000 locked atoms fall short. A second sponsor can supply the last atom. |
| 4,000,000 atoms burned before activation | The same threshold now requires 60,001 atoms. Each ticket can be refunded once under the activation rules. |

## Reproduce

Use the repository lockfile and the compiler built from it. Place the exact
Core, Insurance and Incentives binaries listed in `programs.json` in `build/`.
The signed transaction harness verifies all three hashes before use.

```sh
mkdir -p build
lake build --wfail Percolator.FutarchyGenesisModule Percolator.Verify.ImplCheck.FutarchyGenesis
lake build --wfail Percolator.Futarchy.Proofs.GenesisHistory \
  Percolator.Futarchy.Proofs.GenesisFunding Percolator.Futarchy.Proofs.GenesisOpen
lake build lean-svm:lean-svm
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build \
  Percolator.FutarchyGenesisModule Percolator.Futarchy.Genesis.dispatch \
  -o build/futarchy_genesis.so --certify
python3 -m pip install solders==0.29.0
python3 -B scripts/test_futarchy_genesis.py --build build -v
```

The Lean promises live in [Audit](../Percolator/Futarchy/Audit). Machine proofs
live in [Proofs](../Percolator/Futarchy/Proofs). Signed LiteSVM transactions
exercise the external token and reserve programs. The Lean arithmetic and
handler promises do not model those external programs' execution. Source DSL
bounds, compiler refinement and the separate IR read-bounds checker are
distinct checks. The pinned compiler certified refinement of the 253,672-byte
Genesis ELF. The optimized IR read-bounds check returned `NOT CERTIFIED`.
The expected SHA-256 for that ELF is
`527bde937ef64161c8e46055792077b94690343726c0175e883affb9dc579fa5`.
