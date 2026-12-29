# Decision market governance

This draft starts at settlement. A distributor can name this program and its
realm at initialization. The existing voting program remains available. Core
and Incentives have no new instructions or privileges.

**Development only.** The standalone settlement tests supply both records
in LiteSVM. The [timed entry](futarchy-live.md) opens a realm and proposal,
creates its own decision record, trades on three markets and seals the
observations. The [Genesis entry](futarchy-genesis.md) adds insurance-backed
voting, COIN distribution and the activation threshold. The [integration review](futarchy-integration.md)
separates the proved proposal transitions from remaining transaction-level
obligations.

## What to review

- [The handlers](../Percolator/Futarchy/Impl/Resolve.lean) and
  [dispatch](../Percolator/FutarchyModule.lean)
- [The six promises](../Percolator/Futarchy/Audit/Resolve.lean) about the two
  reads, the decision, the declared writes and handler bounds

The settlement takes exactly two writable accounts, a 144-byte GVRP and
a 168-byte FDEC. The instruction is a single byte, 0. The observation binds
the proposal key, number, realm and voting deadline. Its two integer TWAPs
use the same scale and window. Each has two 64-bit words. The low words
are at offsets 88 and 96, the high words at 112 and 120. The timed entry
binds its pool at offset 128. Genesis tracks locked COIN at offset 160.

PASS requires a strictly higher TWAP, positive prices and no recorded gap.
An unsealed record is refused. Timed seals even when observations are
missing, marking a gap so settlement returns FAIL. GVRP retains the distributor's
status values. On FAIL its status remains zero and its provider-reserved
byte at offset 7 becomes 1. A second record cannot reopen a loss.

Instruction 1 takes a read-only winning veto and its writable target. The
target must be a passed AddTarget, SetWeight or SetRate of the same realm.
The target key and number must both match. Incentives still determines if
the pending change can be cancelled. No instruction here transfers tokens.

## Reproduce

Use the Lean toolchain and lean-svm revision pinned by this repository.
In a Python environment with solders 0.29.0, run

```sh
lake build --wfail Percolator.Futarchy.Proofs.Resolve Percolator.Verify.ImplCheck.Futarchy Percolator.IncentivesModule
lake build lean-svm:lean-svm
mkdir -p build
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake env "$compiler" build Percolator.FutarchyModule Percolator.Futarchy.dispatch -o build/futarchy.so --certify
lake env "$compiler" build Percolator.IncentivesModule Percolator.Incentives.entry -o build/incentives_module.so --certify
python3 -B scripts/test_futarchy.py build/futarchy.so --incentives build/incentives_module.so
```

The integration test verifies the Incentives digest in programs.json.
It settles a veto market, marks the original proposal and cancels the
pending rate in a single signed transaction. The full repository audit
still uses `lake build --wfail Percolator` and
`lake env lean -DwarningAsError=true scripts/AxiomAudit.lean`.

## Governance history

The [proposal history](../Percolator/Futarchy/Audit/GovernanceHistory.lean)
tracks each realm's next number and the status of each proposal. Its
[proofs](../Percolator/Futarchy/Proofs/GovernanceHistory.lean) establish
`OneProposalPerNumber`, `WhatPassedStays` and `WhatFailedStays` for this
model. The [Incentives bridge](../Percolator/Verify/FutarchyGovernanceBridge.lean)
derives the original `GovernanceKeeps` if the two chains project to a
reachable state and a sequence of these transitions.

It remains to derive that projection from the integrated program's
transaction history, including calls and transactions by other programs,
and to construct the corresponding Lean witnesses from initialization.
Release evidence is tracked [separately](futarchy-integration.md).
