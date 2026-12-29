# DAO liquidity for one decision at a time

The [combined handler](../Percolator/FutarchyLPModule.lean) owns the pool,
the two claim records and the settlement record. Deploying the standalone
spot and claims examples separately does not give them shared authority.

## What happens to 101 COIN and 203 USDC

All quantities below are in mint atoms. With 101 and 203 in trading
reserves, spot retains 51 and 102. PASS and FAIL each show 50 and 101.
Each outcome is a different claim on the same assets. Pending trading fees
remain in spot. Launch changes only the pool record. Holding two conditional
balances never doubles the collateral available at settlement.

The [opening and release handlers](../Percolator/Futarchy/Impl/LP.lean)
use the [allocation and recovery rules](../Percolator/Futarchy/Impl/LPMath.lean)
of MetaDAO's [launch_proposal](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/instructions/launch_proposal.rs)
and [finalize_proposal](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/instructions/finalize_proposal.rs).
Each half must be positive and meet the DAO's minimum for that asset.
The minimum applies to the conditional allocation after rounding.
No fee rate or liquidity minimum is hardcoded.

## Accounts and operations

Use a fresh 736-byte FSPT. The original spot fields occupy bytes 0–271.
The decision and two FCLM keys start at 272. The PASS and FAIL ledgers at
368 and 400 each contain base, quote, base fees and quote fees as little-endian
u64 values. The two minima start at 432. Four public keys starting at 448
identify the pool's pCOIN, fCOIN, pUSDC and fUSDC wallets in that order.
Bytes 576–735 hold the [sampling clock and observations](futarchy-live.md).
A legacy pool needs a new account. This draft provides no migration.

| Opcode | Operation | Accounts in order |
| --- | --- | --- |
| 0–5 | Settle, veto, initialize, split, merge, redeem | Same as [claims](futarchy-claims.md) |
| 6–10 | Initialize, sell, buy, collect base, collect quote | Same as [spot](futarchy-spot.md), with the opcode increased by six |
| 11 | Launch | Pool W, decision, proposal, base FCLM, quote FCLM, base vault, quote vault, four LP wallets |
| 12 | Release | Pool W, decision, base vault, quote vault, four LP wallets |
| 13 / 14 | Redeem LP base / quote | Pool, decision, pool PDA, FCLM W, spot vault W, collateral mint, escrow W, PASS mint W, LP PASS wallet W, FAIL mint W, LP FAIL wallet W, claim PDA, SPL Token, this program |

W means writable. Operations 11–14 take only the opcode. At launch the
pending proposal and decision must agree on key, number, realm and deadline.
This draft uses the DAO authority key as the realm. Each FCLM must have the
right decision and collateral mint. The caller supplies existing initialized
SPL wallets with the correct claim mints and pool authority. Rust initializes
associated token accounts as needed. Here the four specific addresses are
pinned at launch and remain fixed for the entire proposal.

At the deadline seal with 19 if using Timed. Use 0, then 13 and 14 for
each nonempty pair, then 12.
These instructions can share one transaction. [The pool PDA](../Percolator/Futarchy/Impl/LPRedeem.lean)
signs a call to opcode 5 of the same program. Both conditional balances burn,
including the losing side, and only the winner pays into the original spot
vault. Release checks that all four registered wallets are empty and that
both original vaults cover reserves plus fees. It adds only the winner's
reserves and fees, clears the links and makes the pool available again.
Unsolicited transfers cannot increase recorded reserves.

## Review and limits

- [Arithmetic promises](../Percolator/Futarchy/Audit/LPMath.lean) cover
  rounding, minima, conservation, winner selection for recovery and the
  exact round trip without trades.
- [Handler promises](../Percolator/Futarchy/Audit/LP.lean) cover account
  binding, backing, updates, bounds and the requested signed CPI. Signed
  LiteSVM tests exercise the token program and transaction rollback.
- The standalone LP tests supply pending GVRP and FDEC records and
  observations. Timed creates the records on chain. Genesis checks the
  elected plan and bonded COIN at admission. Launch accepts the first valid
  pair for a pending decision and pins it for later trading and redemption.
  A canonical pair before launch remains [open](futarchy-integration.md).
- Direct spot trades and fee collection remain blocked during a live decision.
  [Live and Timed](futarchy-live.md) add opcode 15 for trading across all
  three markets. Timed also computes the observations. Do not use with
  real funds.

## Reproduce

Use the repository toolchain, solders 0.29.0, Rust and a local clone of
MetaDAO's programs containing commit `9736d016c3d1ee39560d8aee6a1148769f3e2e3a`.

```sh
lake build --wfail Percolator.Futarchy.Proofs.LP Percolator.Verify.ImplCheck.FutarchyLP
lake build lean-svm:lean-svm
mkdir -p build
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.FutarchyLPModule Percolator.Futarchy.LP.dispatch -o build/futarchy_lp.so --certify
python3 -B scripts/test_futarchy_lp.py --build build -v
python3 -B scripts/compare_lp.py ../programs --build build
```

[The comparison](../scripts/compare_lp.py) compiles the pinned Rust calculations
in temporary storage. The 128 cases include eight rejected launches, eight
no-trade results and 112 recoveries from Rust swap snapshots. The test
installs pre-resolution ledgers and their common SPL backing, then uses SPL
splits and transfers for unmatched claims. Settlement, burns, redemption
and release execute on the signed LiteSVM path. This comparison excludes
pricing in Lean during the vote, Rust governance policy and Squads CPIs.
