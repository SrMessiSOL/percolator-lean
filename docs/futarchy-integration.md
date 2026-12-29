# Futarchy integration and release checks

**Development only.** The signed flows run in LiteSVM. The compiler certifies
refinement for Genesis and Reward. The separate optimized IR read-bounds
requirement is still open. Neither program should be described as having
that certificate.

This review compares the fork at [the auction integration](https://github.com/SrMessiSOL/percolator-lean/commit/01df19d6cceeef73bd68a01f5621777a0ad3ede8)
with [Percolator Lean](https://github.com/aeyakovenko/percolator-lean/tree/46d0be2d2f85fe24987f4424a7b0d1309871d558)
and its [locked lean-svm](https://github.com/aeyakovenko/lean-svm/tree/8393f43f591e5caf7a0b4e68725d0d231bc7bc44).
The changes here add proof, testing and diagnostic code. The on-chain
entry points, token flows and voting rules are unchanged.

## What is established

| Boundary | Evidence | Limit |
| --- | --- | --- |
| Account and instruction data used in handler checks | [GenesisChecksInside](../Percolator/Futarchy/Proofs/DispatchBounds.lean) covers all 49 registered operations through the real dispatch. [Reward](../Percolator/Proofs/ChecksInsideReward.lean) uses the same upstream predicate. | The predicate covers guarded checks before updates. Address checks, continuations, calls and compiled memory accesses have separate obligations. |
| Account count and operation | [GenesisDispatchArity](../Percolator/Futarchy/Proofs/DispatchArity.lean) maps every successful own instruction to a listed handler with its exact account count, final state and CPI trace. Empty instructions, unlisted tags and retired ops 33 and 41 cannot succeed. | This is the dispatch property discussed in [#490](https://github.com/aeyakovenko/percolator-lean/issues/490). It does not describe every effect of the selected handler. |
| Proposal history | [OneProposalPerNumber, WhatPassedStays and WhatFailedStays](../Percolator/Futarchy/Audit/GovernanceHistory.lean) hold over [checked transitions](../Percolator/Futarchy/Proofs/GovernanceHistory.lean). The address and terms persist. PASS can become vetoed. FAIL is final. | Transition inputs and net record effects are modeled. Proving that every real transition projects to this model is still required. |
| Incentives | [GovernanceBridge.keeps](../Percolator/Verify/FutarchyGovernanceBridge.lean) derives the actual [GovernanceKeeps](../Percolator/Incentives/Proofs/TargetOnce.lean) contract given those projected histories. | The original proof for coin voting assumes that specific governance program's history. It cannot be applied directly to this producer. |
| Live actions | [Signed tests](../scripts/test_futarchy_genesis.py) run rate, weight and target changes and their vetoes. Unsuccessful or late actions release the LP and refundable bonds. | Tests demonstrate concrete paths. Lean witnesses for all allowed histories from initialization remain open. |

## Why the release check is blocked

[The optimized programs](https://github.com/SrMessiSOL/percolator-lean/actions/runs/52464533656)
were built with the strict compiler. These are static counts of sites in
the IR. A site count is neither a count of executed calls nor evidence of
an out-of-bounds read.

| Optimized program | ELF bytes | CPI sites | Helpers containing CPI | PDA derivation sites | Clock or rent sites |
| --- | ---: | ---: | ---: | ---: | ---: |
| Genesis | 322,440 | 34 | 26 | 33 | 22 |
| Reward | 36,000 | 4 | 4 | 3 | 3 |

[The direct replay](https://github.com/SrMessiSOL/percolator-lean/actions/runs/52465094652)
counts 26 of 82 Genesis helpers and 4 of 14 Reward helpers with a CPI,
including library code. It reports 178 and 18 allocation statements
respectively. Both full programs returned `BLOCKED` with a 32-slot search.
The matcher passed at one slot, and an unrelated file was rejected.

The [unmodified checker](https://github.com/aeyakovenko/lean-svm/blob/8393f43f591e5caf7a0b4e68725d0d231bc7bc44/LeanSVM/Compiler/DataLenBoundsVC.lean)
requires a CPI-free contract for each called helper it checks. For example,
the Genesis rate handler calls Incentives, and Reward settlement burns
through SPL Token. The checker also has no transfer rule for
`sol_try_find_program_address` or `sol_create_program_address`. Its
`alloc` result loses pointer information needed for sysvar destinations.

The [fork replay tool](../scripts/FutarchyReadBounds.lean) recompiles the
named entry with strict replay and compares every ELF byte. It asks the
original inference engine to search up to 32 slots instead of the default
16. A live swap uses 26. It then checks the certificate against the **whole
unchanged optimized program**. It also rejects a certificate whose minimum
slot assumption excludes a valid shorter call. The shortest supported calls
use two accounts for Genesis and six for Reward. The one-account
`TestMatcher` is the positive control. A different ELF must fail.

A wider search cannot supply a missing proof rule. The tool proves that a
checked helper contract requires `funcHasNoCpi`, that unsupported syscalls
are refused at any slot limit and that acceptance entails the original VC.
The open work includes invalidating or re-establishing length facts across
CPIs, proving syscall memory footprints and proving the allocator count,
object sizes and protection of the stack counter. Treating an allocation
as an unrestricted stack pointer would be unsound. See
[lean-svm #265](https://github.com/aeyakovenko/lean-svm/issues/265) and
[the outstanding IR proof](https://github.com/aeyakovenko/lean-svm/issues/136#issuecomment-8070418247).

### Reproduce

Use the locked Lean toolchain in the repository root. The commands below
build development artifacts. The final command returns nonzero until both
images have certified read bounds.

```sh
lake build --wfail Percolator.Futarchy.Proofs.DispatchBounds \
  Percolator.Futarchy.Proofs.DispatchArity Percolator.Futarchy.Proofs.GovernanceHistory \
  Percolator.Verify.FutarchyGovernanceBridge Percolator.Proofs.ChecksInsideReward \
  Percolator.RewardModule Percolator.TestMatcher futarchy-read-bounds
lake build lean-svm:lean-svm
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p build
lake env "$compiler" build Percolator.TestMatcher Percolator.TestMatcher.entry \
  -o build/test_matcher.so --certify --require-read-bounds
lake env .lake/build/bin/futarchy-read-bounds matcher build/test_matcher.so
lake env "$compiler" build Percolator.RewardModule Percolator.Reward.Handlers.dispatch \
  -o build/reward_module.so --certify
lake env "$compiler" build Percolator.FutarchyGenesisModule Percolator.Futarchy.Genesis.dispatch \
  -o build/futarchy_genesis.so --certify
bash scripts/check_futarchy_read_bounds.sh build
```

The replay executable returns 0 for a checked certificate, 2 for missing
bounds evidence and 1 for input or compilation errors. The
[combined check](../scripts/check_futarchy_read_bounds.sh) tests both
artifacts and keeps an error if either one fails. The diagnostics job
tests this behavior and reports the release decision separately. A
successful diagnostics run alone does not authorize release. See the
[combined verification run](https://github.com/SrMessiSOL/percolator-lean/actions/runs/52465559836).

## Remaining integration work

1. **Prove actual transaction histories.** Show that opening, proposing,
   settling and vetoing have precisely the projected effects. Show that
   all other operations, CPI continuations and unrelated transactions
   preserve the relevant records. Then lift the Incentives use-once result
   to this producer and supply reachable Lean witnesses. Follow the
   [upstream audit structure](https://github.com/aeyakovenko/percolator-lean/issues/247).
2. **Identify conditional claims before admission.** A decision has a
   canonical address. Its collateral records presently accept fresh signed
   keys. [Launch](../Percolator/Futarchy/Impl/LP.lean) pins the first valid
   pair and later operations check it. A unique mapping from decision and
   collateral mint to claim record would make pre-launch tokens discoverable.
   This is a fork integration choice. It has not been adopted here.
3. **Exercise cross-program boundaries.** Preserve the existing full veto
   period plus an epoch of margin, including burns between proposal creation
   and admission. Bonded COIN controls admission. The decision uses TWAP,
   so coin-majority formulas from the original Governance module do not
   carry over directly. For a queued exit during grace, send score submission
   and the request atomically in that order. See [#459](https://github.com/aeyakovenko/percolator-lean/issues/459)
   and the separate [cross-program proof questions](https://github.com/aeyakovenko/percolator-lean/issues/469).
4. **Prepare the client and operator flow.** Verify program identities and
   independent decision liquidity. Monitor observations, seal and settle the
   decision, then apply a successful action or bundle its veto and cancellation.
   Retry eligible auctions, claims and exits. Exercise these paths from a
   fresh deployment and verify release artifacts before adding Genesis to
   the manifest. The [instruction guide](futarchy-genesis.md) describes the
   current account order and timing.

### Decisions that remain unchanged

Core fees go to native Reward auctions independently of decision liquidity.
A positive residual in Insurance or Buffer prevents Core closure. Its
beneficiary is [undecided upstream](https://github.com/aeyakovenko/percolator-lean/issues/395#issuecomment-8052372907).
Rounding can separately leave quote in Reward pending claims. Both are
tracked in [#409](https://github.com/aeyakovenko/percolator-lean/issues/409).
There is no sweep. The fork implements the three Incentives action types
and vetoes. Adding fee governance, a Squads authority or a new funding
rule would be a separate design decision. The [bootstrap question](https://github.com/aeyakovenko/percolator-meta/issues/453)
does not establish such a requirement.
