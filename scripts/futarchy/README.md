# DAO spot and conditional markets

[Markets.lean](Markets.lean) is an executable specification of one spot pool
and at most one active pair of decision markets. The model holds balances
as numbers. See [Live and Timed](../../docs/futarchy-live.md) for the Lean
handler implementations with SPL custody, trading and slot-based observations.

The reference for economic behavior is
[MetaDAO's Futarchy AMM](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/programs/futarchy/src/state/futarchy_amm.rs).
This is an independent Lean model. The comparison uses a local checkout of
the [original programs under their own license](https://github.com/metaDAOproject/programs/blob/9736d016c3d1ee39560d8aee6a1148769f3e2e3a/LICENSE).

## Rules

- Dedicate half of each live spot reserve to the decision. PASS and FAIL
  have mutually exclusive claims on this same collateral. Odd atoms, prior
  fees and the other half stay in spot.
- Use the same DAO fee in all three markets. Charge the input asset, round
  the fee up, and price only the net input. The trader receives any additional
  output from the internal arbitrage search. Check slippage on that output.
- Update the capped observation before trading, at most once per minute.
  Include the last interval when reading the integer TWAP. A higher PASS
  price wins with zero premium. A tie or a recorded liquidity gap fails.
  An oracle without enough history cannot settle a proposal.
- Return only the winner's reserves and fee balances to spot. All collectible
  fees go to the DAO treasury in their original assets. The model proves
  that only winning fees can return, pending fees cannot be swept, a second
  sweep cannot collect the same balances again, and a successful sweep
  credits both assets in full without changing trading reserves or the rate.

The model accepts a rate at launch. Genesis, governance changes to that
rate and a treasury spending policy are outside this model. The 50 bps used for comparison is
the upstream Rust fixture. It does not set a default for a DAO.

## Checks

Run `lean -DwarningAsError=true scripts/futarchy/Markets.lean` with Lean
4.36.0. This checks four fee theorems and 24 executable examples.

To compare swaps, use PowerShell 7 with Lean, rustc and Git on PATH.
Provide a local clone containing commit `9736d016` of metaDAOproject/programs.

```powershell
./scripts/futarchy/compare.ps1 -Programs ../programs
./scripts/futarchy/compare.ps1 -Programs ../programs -Oracle
```

The script reads the pinned objects directly from Git. It compiles the
Rust swap and arbitrage functions in temporary storage. It compares trader
output and all twelve fee and reserve balances over 200 states, three
venues and both directions. The comparison replaces Anchor checks with
assertions and stubs time and observation updates. It excludes the oracle,
settlement, token custody, overflow cases and transaction costs.

The second command runs the original Rust oracle separately. It compares
100 histories of 32 observation attempts, including delayed starts, the
one-minute gate, empty reserves, capped price movement and accumulator
wraparound. Each attempt checks both the immediate TWAP and the TWAP after
a final interval. An unavailable price must agree on both sides.

Run `python3 -B scripts/replay_markets.py build/futarchy.so` with solders
0.29.0 to replay 72 model histories with four fee rates through the
compiled settlement handler. Each history trades three times and closes
the market. The test seeds the resulting TWAPs in LiteSVM, checks both
records after settlement and exercises collection in the Lean model.

The [timed suite](../test_futarchy_timed.py) uses the Lean program to open
the realm and proposal and populate the FDEC. Its configurable slot interval
differs from this model's one-minute gate. With no weighted observation,
Timed marks a gap and settles FAIL so the DAO can recover its liquidity.
