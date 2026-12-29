# Trading during a proposal

[Timed](../Percolator/FutarchyTimedModule.lean) combines the DAO's spot
pool, two conditional markets, slot-based observations and settlement in
one Lean program. [Live](../Percolator/FutarchyLiveModule.lean) isolates
trading for comparison with MetaDAO. Its tests supply the observation
record. Each test loads one entry in a fresh LiteSVM bank.

**Development only.** Timed reuses the original governance handlers for
realm and proposal creation. The [Genesis entry](futarchy-genesis.md)
adds the election and checks locked COIN when opening PASS/FAIL. Selection
of canonical claim records before launch remains open. The available
proposal actions cover Incentives and vetoes. A spot fee change would
require an additional governance policy.

## Running a timed decision

Use the [LP account order](futarchy-lp.md) for opcodes 0–14. Integers
are unsigned and little-endian. Token quantities use mint atoms, and time
uses Solana slots. W denotes writable and S denotes signer.

1. Allocate the realm and use its key as the DAO signer to initialize a
   funded pool with 6. The DAO sets one fee in basis points and the two
   minimum conditional reserves. Configure the sampling clock once with
   16 while the pool is idle. Interval and cap must be positive.
2. Open the realm with 20 and a proposal with 21. Call 17 to create its
   FDEC once the clock is configured and before the deadline. Initialize
   a [claim vault](futarchy-claims.md) for each asset with 2. Prepare the
   four conditional wallets under the pool PDA.
3. Launch with 11. The pool binds those records and wallets, allocates
   half of each pricing reserve and starts all three observations at the
   configured initial value. The time remaining to the deadline must
   exceed both the sampling interval and the start delay.
4. Before the deadline, use 15 for spot, PASS or FAIL. If an observation
   is due, call 18 first. Both instructions can share a transaction. Direct
   spot instructions 7–8 and treasury collection 9–10 require an idle pool.
5. At or after the deadline call 19 to write both final TWAPs, then 0 to
   settle. Redeem each nonempty pair of LP wallets with 13 or 14. Release
   with 12 after both assets are backed and all four wallets are empty.
   The winning reserves and fees return to separate spot balances. Anyone
   may trigger collection into the DAO's two registered treasury accounts.

| Op | Data after the opcode byte | Accounts in order |
| --- | --- | --- |
| 15 Trade | venue u8, side u8, gross u64, minimum output u64 | 26 accounts listed below |
| 16 Configure | interval u64, delay u64, initial u128, cap u128 | pool W, DAO S |
| 17 Create decision | empty | decision W, payer WS, proposal, pool, System Program |
| 18 Observe | empty | pool W, decision |
| 19 Seal | empty | pool, decision W |
| 20 Open realm | voting period u64 | realm WS, mint, escrow vault, escrow authority PDA |
| 21 Create proposal | action kind u8, target kind u8, new value u64, target key and receipt program (32 bytes each) | realm W, proposal WS, mint |
| 22 Acknowledge zero | zero u64 | same 12 accounts as a claim movement, LP authority signs |

Live uses the same opcode 15 with the original LP launch and a zero
sampling interval. Only Timed has opcodes 16–21 and the clock-aware launch.

Allocate fresh program-owned accounts for the 88-byte GVRL and 144-byte
GVRP. [OpenRealm](../Percolator/Governance/Impl/OpenRealm.lean) requires
a positive period, a classic SPL mint without freeze authority and a vault
owned by the PDA derived from `[b"govv", realm]`. Timed has no vote-lock
instruction. [Propose](../Percolator/Governance/Impl/Propose.lean)
snapshots the mint supply, assigns the next realm number and starts the
period immediately. The action kinds are AddTarget (0), SetWeight (1),
SetRate (2) and Veto (3). Opening a proposal does not reserve liquidity.

## Trading accounts and pricing

The 19-byte trade instruction uses venue 0 for spot, 1 for PASS or 2 for
FAIL. Side 0 sells base for quote and side 1 buys base with quote. A PASS
buy spends pUSDC and delivers pCOIN. Its input asset group therefore
describes USDC, followed by the COIN group.

- Accounts 1–8 are pool W, decision, trader S, source W, destination W,
  pool PDA, classic SPL Token program and the executing program.
- Accounts 9–17 describe the input asset. Accounts 18–26 describe the
  output asset. Each group contains the FCLM record W, spot vault W,
  collateral mint, escrow W, PASS mint W, LP PASS wallet W, FAIL mint W,
  LP FAIL wallet W and claim PDA.

[Pricing](../Percolator/Futarchy/Impl/CoupledMath.lean) charges the same
rate on all three venues. The direct constant-product swap uses
`floor(gross × (10000 − rate) / 10000)`. The difference accrues to the DAO
in the input asset. A zero direct output is rejected.

The internal search tries up to 100 multiples of `floor(direct output / 100)`
and stops at the first trial that does not increase profit. Its fee-free
round trips exchange spot against paired conditional claims. The trader
receives the direct output plus the best improvement. Unmatched gains
accrue to conditional fee balances. The minimum applies to the entire
payout. The handler checks all three reserve products and accounts for
both possible settlement outcomes.

[Payment](../Percolator/Futarchy/Impl/LiveTokens.lean) takes the signed
gross input. For a conditional trade the LP merges matched input claims,
splits only enough collateral to cover any output shortfall and pays the
chosen token. Spot trades transfer the underlying assets directly.
Both venues use a fixed sequence of two self-calls between the transfers.
Each call with quantity zero uses 22, which checks its arguments, performs
no writes and calls no token program. The regular claim instructions
continue to require a positive quantity.

## Observation rules and storage

[Clock initialization](../Percolator/Futarchy/Impl/ClockInit.lean) creates
one 168-byte decision PDA per proposal using `[b"FDEC", proposal]`. Bytes
128–159 bind the pool. Bytes 160–167 track aggregate COIN support for
[Genesis admission](futarchy-genesis.md). The current 736-byte FSPT extends the
[LP layout](futarchy-lp.md) with the following fields. Each u128 holds
the low u64 followed by the high u64.

| Offset | Fields |
| --- | --- |
| 576, 584 | Sampling interval and start delay in slots |
| 592, 608 | Initial price and maximum absolute change per sample, both u128 |
| 624, 632 | Start slot after delay and last observation slot |
| 640, 672, 704 | PASS, FAIL and spot respectively, each an observed u128 followed by an accumulated u128 |

[Sampling](../Percolator/Futarchy/Impl/Observe.lean) reads the three
pre-trade reserve ratios on a common clock. A call before the next interval
leaves the observations unchanged. When due, the previous observation earns
weight for elapsed slots after the delay. The new observation moves toward
`floor(quote × 10^12 / base)` by at most the cap. A call during the delay
can change the observation without adding weight.

[Accumulation](../Percolator/Futarchy/Impl/SlotMath.lean) wraps modulo
2^128. Sealing extends the last observations only to the deadline and
divides by the slots from the delayed start to that deadline. The seal
flags missing coverage if the last sample is at or before the delayed
start or either conditional accumulator is zero before the final interval.
A call during the delay alone cannot establish coverage. Missing coverage
forces FAIL and still allows LP recovery. With coverage,
[settlement](futarchy.md) requires PASS strictly above a positive FAIL
TWAP. There is no extra margin. A tie fails.

MetaDAO's [reference](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/state/futarchy_amm.rs)
uses Unix seconds and a one-minute sampling gate. Timed uses configurable
slots, so the Rust swap comparison excludes oracle timing. The audit pages
specify [trading invariants](../Percolator/Futarchy/Audit/CoupledMath.lean),
[token routing](../Percolator/Futarchy/Audit/LiveTokens.lean),
[observation arithmetic](../Percolator/Futarchy/Audit/SlotMath.lean)
and [clock handling](../Percolator/Futarchy/Audit/Clock.lean).
These promises do not establish end-to-end governance or proposal history.

The handler bounds proofs apply to the Lean DSL. The compiler's independent
`read-bounds` check on optimized IR remains unproven. The pinned version
[searches up to 16 account slots](https://github.com/aeyakovenko/lean-svm/blob/8393f43f591e5caf7a0b4e68725d0d231bc7bc44/LeanSVM/Compiler/DataLenBoundsInfer.lean#L127)
by default. A live swap uses 26 accounts. `--certify` checks compiler
refinement separately. The [integration review](futarchy-integration.md)
explains the checked Genesis dispatch, the search through 32 slots and
the remaining limitations of the optimized IR checker.

## Reproduce locally

Use the pinned Lean toolchain and lean-svm revision, Python 3.10+ and
`solders==0.29.0`. The signed tests use in-memory LiteSVM banks.

```sh
lake build --wfail Percolator.Verify.ImplCheck.FutarchyLive Percolator.Verify.ImplCheck.FutarchyTimed
lake build --wfail Percolator.Futarchy.Proofs.CoupledMath Percolator.Futarchy.Proofs.LiveTokens Percolator.Futarchy.Proofs.SlotMath Percolator.Futarchy.Proofs.Clock
lake build lean-svm:lean-svm
mkdir -p build
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake env "$compiler" build Percolator.FutarchyLiveModule Percolator.Futarchy.Live.dispatch -o build/futarchy_live.so --certify
lake env "$compiler" build Percolator.FutarchyTimedModule Percolator.Futarchy.Timed.dispatch -o build/futarchy_timed.so --certify
python3 -B scripts/test_futarchy_live.py --build build -v
python3 -B scripts/test_futarchy_timed.py --build build -v
```

[Live tests](../scripts/test_futarchy_live.py) check physical SPL backing,
slippage, rollback and both payouts. [Timed tests](../scripts/test_futarchy_timed.py)
open the realm and proposal, create the decision and derive the prices
from trades. Scenarios include a price reversal in the last slot, missing
coverage and sealing after the deadline.

To check the full path through Toly's original Incentives binary, also run

```sh
lake build --wfail Percolator.IncentivesModule
lake env "$compiler" build Percolator.IncentivesModule Percolator.Incentives.entry -o build/incentives_module.so --certify
python3 -B scripts/test_futarchy_timed_incentives.py --build build -v
```

This test verifies the binary hash against `programs.json`, assigns the
COIN mint to the Incentives PDA, and trades both outcomes of a SetRate
proposal in separate banks. It checks the effective cap in the epochs
before and after activation, including rejection of a second application.

For the optional differential tests, install rustc and supply a local clone
of MetaDAO programs containing `9736d016c3d1ee39560d8aee6a1148769f3e2e3a`.

```sh
python3 -B scripts/compare_live.py ../programs --build build
python3 -B scripts/compare_timed.py ../programs --build build
```

[The trading comparison](../scripts/compare_live.py) runs 384 swaps across eight
histories at the reference fee of 50 bps. It checks trader output, all
twelve reserve and fee balances after each swap, and each final settlement.
Rust supplies expected results only. The signed Lean transactions run
from launch through redemption without inserting post-trade snapshots.

[The oracle comparison](../scripts/compare_timed.py) checks 192 sample
attempts across three venues and 16 sealed TWAP values. It uses a 60-slot
interval and feeds the same integers to the Rust timestamp functions.
This checks the arithmetic on identical inputs. It does not equate a
Solana slot with a second of wall-clock time.
