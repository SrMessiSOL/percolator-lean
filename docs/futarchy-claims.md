# Conditional claims on COIN and USDC

The [claims entry point](../Percolator/FutarchyClaimsModule.lean) keeps the
[settlement and veto](futarchy.md) instructions at opcodes 0 and 1. It
adds four instructions for one collateral asset per vault. Run one vault
for COIN and another for USDC, with the same decision account. Each asset
has two independently transferable classic SPL claims, PASS and FAIL.

Depositing 100 COIN locks 100 COIN and creates 100 pCOIN and 100 fCOIN.
Before resolution the holder can return 30 matching pairs for 30 COIN.
If Alice sends Bob the remaining 70 pCOIN, Bob can redeem 70 COIN when
PASS wins. If FAIL wins, Alice's 70 fCOIN pay instead. The two sets never
represent 140 withdrawable COIN.

## Instructions

[Initialization](../Percolator/Futarchy/Impl/ClaimVault.lean) requires a
fresh 176-byte program-owned signing record, a pending FDEC, a collateral
mint and vault, two fresh outcome mints and the vault authority. The
authority is the canonical PDA derived from `[b"FCLM", record]`. Outcome
mints have zero supply, matching decimals, the PDA as mint authority and
no freeze authority. The collateral's own mint policy still applies.
Only collateral deposited by a split increases the locked balance.

| Op | Payload after opcode | Effect |
| --- | --- | --- |
| 2 Initialize | empty | Bind decision, collateral, escrow and outcome mints |
| 3 Split | amount | Transfer in and mint an equal amount of each claim |
| 4 Merge | amount | Burn matching pairs and release the same amount |
| 5 Redeem | empty | Burn both balances in the supplied accounts and release the winner's amount |

An amount is a little-endian unsigned 64-bit number of token atoms. The
[three movements](../Percolator/Futarchy/Impl/ClaimTrade.lean) use the same
accounts in order. W denotes writable and S denotes signer.

1. Vault record W, decision, user S
2. User collateral W, collateral mint, collateral vault W
3. PASS mint W, user's PASS account W
4. FAIL mint W, user's FAIL account W
5. Vault authority, classic SPL Token program

The user must own all three personal token accounts. Settlement locks out
split and merge. Redemption requires the final outcome in the vault's own
FDEC. There is no winner or payout argument. The holder can burn losing
claims for zero even after the winner has withdrawn the full collateral.
An empty pair of accounts cannot redeem twice.

## Review

- [Transfer math](../Percolator/Futarchy/Impl/ClaimMath.lean) and
  [five promises](../Percolator/Futarchy/Audit/ClaimMath.lean) quantify
  backing per live outcome. The proof assumes SPL executes the declared
  mint and burn amounts and cannot burn more than the outstanding supply.
- [Handler promises](../Percolator/Futarchy/Audit/ClaimFlow.lean) bind the
  read accounts, decision, quantities, writes and requested token calls.
- [Read and update bounds](../Percolator/Futarchy/Audit/ClaimBounds.lean)
  apply to all four vault instructions.

The decision record is the settlement authority for these claims. The
proposal issuer and trading oracle are still missing. A future admission
instruction must select the vault pair before the DAO commits liquidity.
This code does not choose a canonical pair for the DAO, move half of its
reserves, price conditional trades or couple the three pools. Do not fund
these draft programs on a network.

## Reproduce

Use the repository's pinned toolchain and solders 0.29.0. For the combined
test build the [spot](futarchy-spot.md) and [Incentives](futarchy.md)
binaries as well.

```sh
lake build --wfail Percolator.Futarchy.Proofs.ClaimFlow Percolator.Futarchy.Proofs.ClaimBounds Percolator.Verify.ImplCheck.FutarchyClaims
lake build lean-svm:lean-svm
mkdir -p build
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.FutarchyClaimsModule Percolator.Futarchy.Claims.dispatch -o build/futarchy_claims.so --certify
python3 -B scripts/test_futarchy_claims.py build/futarchy_claims.so -v
python3 -B scripts/test_futarchy.py build/futarchy_claims.so --incentives build/incentives_module.so -v
python3 -B scripts/test_futarchy_flow.py --build build -v
```

The combined test creates mints, token accounts and balances through real
System and SPL instructions in LiteSVM. It purchases COIN, collects USDC
fees, splits the purchased tokens and transfers the PASS tokens to another
user. A single transaction settles a veto, marks the target, cancels the
pending change in Incentives and pays the new claim holder. The test bank
supplies the initial proposal, price observation and Incentives records.
