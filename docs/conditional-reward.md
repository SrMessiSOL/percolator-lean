# Conditional Reward

This candidate adds one independent Lean entry,
[`Percolator.Conditional.dispatch`](../Percolator/Conditional/Program.lean).
The existing Reward, Governance and Incentives entries and the release
manifest are unchanged. The question for review is whether a decision
can use ordinary buyback proceeds without maintaining a spot pool.

## A decision

1. Users earn COIN through Incentives. A realm binds one immutable
   configuration to its Reward account and distributor. Configuration
   fixes the grid, lot size, minimum peer volume, fee, windows, caps and
   veto experiment. The signed examples use test quantities.
2. A proposal uses the existing GVRP record. Opening takes both budgets
   from free Reward quote in the slot of proposal creation. It fixes
   the virtual demand of both markets using the current reserve rate.
   Ordinary buybacks can still use free quote.
3. Users deposit COIN and quote in session positions. Principal covers
   the larger requirement across the two exclusive worlds. Fee holds
   cover both worlds. In each window, users alone set the price in
   each book. Eight ticks are scanned from low to high. The first tick
   with maximum matched lots wins. Better limits fill first, then older
   tickets at the same limit.
4. Reward can buy residual lots at that price within its precommitted
   cap. It burns only the residual purchase in the selected world. All
   eligible tickets on both sides pay the rounded-up quote fee on a
   valid decision, including unfilled quantity. Posting adds these fees
   to future free quote. A void round permits direct full withdrawals.
5. PASS requires a strictly larger slot-weighted price sum than FAIL.
   Any missing window, insufficient peer volume in either book or late
   settlement voids the decision. A successful approval publishes the
   proposal. A separate instruction schedules it in Incentives.
6. A veto compares revoke versus keep to the original PASS versus FAIL
   by exact cross-products. The strict experiment requires a larger
   ratio. The alternative also accepts equality when both pairs are
   exactly at opposite endpoints for the full period. These are distinct
   initialization choices. Neither is a production recommendation.
7. A winning veto revokes a scheduled action in the same instruction.
   A replaced or expired action voids the veto. An inconclusive veto
   leaves the change in place. Release instructions return the held
   remainder once its applicable deadline has passed.

## Where to review the program

| Opcodes | Role | Source |
| --- | --- | --- |
| 0–4 | Ordinary buyback | [Reward](../Percolator/RewardModule.lean) |
| 5–8 | Collect earned fees, create a realm or proposal, configure | [Funding](../Percolator/Conditional/Impl/Funding.lean) |
| 9, 24 | Open decisions | [Opening](../Percolator/Conditional/Impl/Opening.lean) |
| 10–14 | Deposit and withdraw both assets | [Custody](../Percolator/Conditional/Impl/Custody.lean) |
| 15–18 | Open books, place orders, seal and combine | [Orders](../Percolator/Conditional/Impl/Orders.lean), [Batches](../Percolator/Conditional/Impl/Batches.lean) |
| 19–20 | Publish the decision and post tickets | [Settlement](../Percolator/Conditional/Impl/Settlement.lean), [Orders](../Percolator/Conditional/Impl/Orders.lean) |
| 21–23, 25 | Open, decide and release veto funds | [Veto](../Percolator/Conditional/Impl/Veto.lean), [Clock](../Percolator/Conditional/Impl/Clock.lean) |

## Verification scope

[The root import](../Percolator/Conditional.lean) includes the candidate in
the project audit. [The implementation check](../Percolator/Verify/ImplCheck/Conditional.lean)
lists the deployed entry modules and the existing shared definitions.
[OnlyListed](../Percolator/Conditional/Audit/Program.lean) specifies which
instruction bytes can succeed. [Placement and posting](../Percolator/Conditional/Proofs/OrderSafety.lean)
connect the dispatcher to the handler preconditions and writes for
opcodes 16 and 20. The signed test clients live under
[scripts/conditional](../scripts/conditional).

### Promises to read

| Call | Promise and scope |
| --- | --- |
| [16 · Place](../Percolator/Conditional/Audit/Place.lean) | Admission in both directions. The trader reserves principal and fees, updates the book and records earlier quantity in the new ticket. |
| [19 · Finish](../Percolator/Conditional/Audit/Finish.lean) | Exact account count and successful-call effects. The observed decision determines spending and writes. The SPL burn reduces escrow and supply equally. |
| [20 · Post](../Percolator/Conditional/Audit/Post.lean) | Admission in both directions. The new position reflects the fill, the fee goes to Reward, and the ticket is consumed. |
| [22 · Veto](../Percolator/Conditional/Audit/Veto.lean) | Given checked inputs and a grid that fits, the plan uses exact price sums. Both fixed policies are covered. The delivery condition includes scheduling and the exclusive deadline. |
| [23 and 25 · Release](../Percolator/Conditional/Audit/Release.lean) | Given the handler's guarded account reads, success requires a positive hold, an elapsed deadline and a representable sum. The two exact writes clear the hold and credit Reward. |

The [read proof](../Percolator/Conditional/ReadProofs.lean) covers all 26
dispatch rows. [Reserve independence](../Percolator/Conditional/ReserveIndependence.lean)
uses the SDK's SIMD-0460 model to vary a non-duplicate slot's growth
reserve. It preserves each guarded query's result, including failures.
This says nothing about the bytes a compiled helper can read.

The [clearing theorem](../Percolator/Conditional/ClearingProofs.lean)
uses the actual eight-tick scan. Its natural-number version requires
both depth totals to fit in a word. [Fee coverage](../Percolator/Conditional/Proofs/SealedFee.lean)
links a ticket to its submission and final book. The [conservation proof](../Percolator/Conditional/Conservation.lean)
starts from zero paired totals, accumulates actual successful plans and
allows posting in any permutation. Its two final equalities are

* position quote plus free Reward quote plus the remaining veto hold
  equals initial position quote plus initial free quote and both holds
* final position COIN plus burned COIN equals initial position COIN.

The intermediate vault equation includes signed changes still due on
unposted tickets. Other sessions and ordinary Reward liabilities are held
fixed. The [signed permutations](../scripts/conditional/test_conservation.py)
exercise interleaved withdrawals against both mints.

[Posting histories](../Percolator/Conditional/Audit/History.lean) use a
fixed list of distinct position keys for one session. Ticket accounts
are separate from positions and Reward. Time may pass between calls if
the accounts stay unchanged. [The proof](../Percolator/Conditional/Proofs/History.lean)
derives ticket uniqueness and both aggregate balance changes from the
calls. [Delivery](../Percolator/Conditional/Proofs/Delivery.lean) connects
an accepted original close and any such posting prefix to the vault
equations, including pending amounts and the actual SPL burn.

### Remaining proof obligations

* Derive the list of positions, book coverage, FIFO offsets, depth bounds
  and correspondence between tickets and posting inputs from the full
  admission history. Show that every admitted order can be posted and
  withdrawn under the applicable runtime and funding assumptions.
* Establish the initial vault backing and rollover from the account
  history. Cover transfers, veto burns and arbitrary interleaving with
  withdrawals, other sessions and ordinary Reward operations.
* Complete public admission and effect promises per [OPS](../OPS.md).
  In particular, expand the release reads into account conditions,
  prove when closing succeeds and connect veto delivery to the callee.
  The axiom audit checks only statements present on the audit pages.
* Compose proposal and clock reads with Incentives scheduling,
  replacement, veto and release proofs for all three action types.
  Re-establish the existing five Reward operations under this dispatcher.
* Distinguish [guarded read bounds](../Percolator/Conditional/ReadProofs.lean)
  from PDA checks, after-hooks, other programs and optimized IR reads.
  The pinned compiler's native `--certify` output reports read bounds
  separately. Replaying Lean modules with a fresh kernel also leaves the
  compiled byte theorem and its connection to the public promises open.

## Reproduction

Use the pinned Lean and lean-svm versions from the repository. The
[workflow](../.github/workflows/conditional-reward.yml) builds the program
and the three existing dependencies from the same checkout, checks their
registered hashes and exercises the signed transactions. For the new
entry specifically, run

```sh
lake build --wfail Percolator.Conditional
bash scripts/check-kernel.sh Percolator.Conditional
lake build lean-svm:lean-svm
mkdir -p build
compiler=.lake/packages/lean-svm/.lake/build/bin/lean-svm
lake env "$compiler" build Percolator.Conditional.Program \
  Percolator.Conditional.dispatch -o build/conditional.so --certify
```

The independent compiled-read and byte-level checks are

```sh
lake env "$compiler" certify Percolator.Conditional.Program \
  Percolator.Conditional.dispatch --require-read-bounds \
  --dump-cert build/ConditionalCert.lean ConditionalCert &&
  lake env lean -DwarningAsError=true build/ConditionalCert.lean

sha256sum build/conditional.so
lake env "$compiler" certify Percolator.Conditional.Program \
  Percolator.Conditional.dispatch --so build/conditional.so --kernel-proof --jobs 1
```

The first check must produce and replay `dataLenBoundsChecked` for
`optProg`. If it fails, no read bound has been established by this test.
For the second, look for a kernel PASS for `certifiedElf_so` and the hash
of the exact file used in LiteSVM. Carry the applicable public statements
with `elf_carries`. The two checks answer different questions.

The full audit job runs on a pull request or a branch push tagged
`[full-audit]`. It builds the root with `lake build --wfail Percolator`
and runs `lake env lean -DwarningAsError=true scripts/AxiomAudit.lean`.

The candidate is outside the release manifest. Use the full
[repository checks](../AUDIT.md#6-how-to-check) before considering a
release.
