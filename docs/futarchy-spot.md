# DAO spot pool between proposals

[SpotPool](../Percolator/Futarchy/Impl/SpotPool.lean) records the DAO's
choice of two classic SPL mints, two funded vaults, two treasury accounts
and one rate in basis points, plus launch minima for each asset.
[SpotTrade](../Percolator/Futarchy/Impl/SpotTrade.lean)
declares both directions and fee collection. [SpotMath](../Percolator/Futarchy/Impl/SpotMath.lean)
uses checked 128-bit intermediate products. The [entry point](../Percolator/FutarchySpotModule.lean)
is a separate sBPF program. It has no instruction to move LP principal
to an administrator or change a fee.

## What the signer authorizes

The new 576-byte program-owned pool and the DAO authority both sign initialization.
The [integrated LP program](futarchy-lp.md) uses the same layout and handlers.
Older 272-byte prototype accounts cannot be reused.
The vault authority is the canonical program address for seeds `[b"FSPT", pool]`.
The pool stores its bump. Use a fresh pool key and fund its two vaults before
initialization. Initialization snapshots their balances as pricing reserves.
The two treasury accounts must belong to the DAO authority. The caller
cannot redirect a collection, even if the treasury account later changes owner.
A treasury that changes owner or sets a delegate must restore the original
configuration before collecting. The instruction does not require an ATA.

All SPL accounts and mints use the classic token program. Wrapped SOL
and vaults with delegates or separate close authorities are excluded. The
pool does not count unsolicited transfers after initialization as fees or
reserves. There is no recovery instruction for those transfers.

| Op | Data after the opcode | Accounts in order |
| --- | --- | --- |
| 0 Initialize | rate, minimum base, minimum quote | pool WS, DAO S, base mint, quote mint, base vault, quote vault, base treasury, quote treasury, authority |
| 1 Sell base | gross, minimum out | pool W, trader S, source W, input mint, input vault W, output vault W, output mint, destination W, authority, SPL |
| 2 Buy base | gross, minimum out | same roles with quote as input |
| 3 Collect base | empty | pool W, base vault W, base mint, base treasury W, authority, SPL |
| 4 Collect quote | empty | same roles with quote |

W denotes writable and S denotes signer. Data starts with one opcode byte.
Every argument is an unsigned 64-bit little-endian integer. The input and
output are measured in the respective mint's smallest units.

A swap transfers the gross input to the vault. Only
`net = floor(gross * (10000 - rate) / 10000)` goes into the pricing reserve.
The rest accrues to the DAO in the input asset. The signed output is
`floor(net * reserveOut / (reserveIn + net))`. Zero output is refused even
when the caller supplies a zero minimum. A rate of 10,000 therefore leaves
no tradable input. The test rate of 50 bps is a comparison fixture only.

Anyone may collect all outstanding fees of one asset. A second collection
without another fee fails. The pool state and all SPL calls commit atomically.
Neither direct swaps nor collection are available with the active flag set.

## Evidence and limits

[Five promises](../Percolator/Futarchy/Audit/Spot.lean) cover the order,
price, reserve conservation, exact writes and SPL calls, and collection.
[Three bounds checks](../Percolator/Futarchy/Audit/SpotBounds.lean) cover
DSL reads and updates. The proofs describe the calls issued. LiteSVM
tests SPL execution and transaction rollback, including failure of the
second transfer after a successful first transfer.

This draft exercises a pre-funded pool. Wiring the signer and rate to Genesis,
changing the rate through an approved proposal, admitting proposals and
switching to the [three-market curve](../scripts/futarchy/Markets.lean)
remain open. This program does not produce TWAPs or execute conditional swaps.
Do not use it with real funds.

## Reproduce

With Lean and lean-svm pinned by the repository and solders 0.29.0 installed, run

```sh
lake build --wfail Percolator.Futarchy.Proofs.Spot Percolator.Futarchy.Proofs.SpotBounds Percolator.Verify.ImplCheck.FutarchySpot
lake build lean-svm:lean-svm
mkdir -p build
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.FutarchySpotModule Percolator.Futarchy.Spot.dispatch -o build/futarchy_spot.so --certify
python3 -B scripts/test_futarchy_spot.py build/futarchy_spot.so -v
python3 -B scripts/compare_spot.py ../programs build/futarchy_spot.so
```

The last command also requires Python 3.10+, rustc and a local MetaDAO programs
checkout containing commit `9736d016c3d1ee39560d8aee6a1148769f3e2e3a`.
It compiles the pinned Rust pool swap in temporary storage, replacing Anchor
checks with assertions. It replays 1,024 positive-output trades at 50 bps in
four independent histories through the certified program. After each trade
it checks the pool record, both wallets, both vaults and both treasuries.
It excludes Rust error behavior, oracle updates, arbitrage during a decision
and compute cost.
