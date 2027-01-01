# Market Governor

Market Governor uses conditional Reward auctions to govern a new Incentives market.
The Lean entry is
[`Percolator.Conditional.dispatch`](../Percolator/Conditional/Program.lean).
The existing Reward, Governance and Incentives entries are unchanged.
The [release manifest](../programs.json) lists the additional binary.
For a new market, create the realm with instruction 6 before initializing
Incentives. Pass the realm as the fourth account to Incentives' `Init`.
Set `govProgram` to the ID of `conditional.so` and `govRealm` to that realm.
The Reward target mint, realm mint and Incentives mint must agree.
This uses free buyback proceeds for conditional auctions. Existing markets
keep their governance. There is no spot pool or migration.

## Replacing the test governor

The [signed substitution cases](../scripts/conditional/test_governor.py)
initialize Incentives with this program and its realm, check both account
owners and exercise the distributor against decisions made by the traders.
The original Governance program is not loaded in these cases. The tests
cover scheduling the same rate twice with a fresh proposal, reusing a
target after cancellation, activation deadlines and the actual epoch
pools. [Pending additions](../scripts/conditional/test_replacement.py)
also cover the rule from #492. Until first activation, a new target's
pending weight cannot be replaced. A timely veto can still cancel it
and return rent to the recorded payer.

## First review

1. Start with the shared [Incentives statements](../Percolator/Incentives/Audit/History.lean).
   The existing governor keeps the same four veto guarantees and the same
   two-period rule. The [veto proofs](../Percolator/Incentives/Proofs/VetoInTime.lean)
   and [delay proof](../Percolator/Incentives/Proofs/TwoPeriods.lean) state what
   each governor must establish. The [compatibility check](https://github.com/SrMessiSOL/percolator-lean/actions/runs/53060147377)
   compares the five original statements and the shared history predicate
   by definitional equality and checks the original proof signatures.
2. Review the conditional entry and its promises in the table below.
   [VetoHistory](../Percolator/Conditional/Proofs/VetoHistory.lean) supplies
   the required history and period proofs for this governor.
3. Check the [signed substitution cases](../scripts/conditional/test_governor.py)
   and [reproduce the checks](#reproduction). The nine original entries in
   [programs.json](../programs.json) retain their sizes and hashes.

| Question | Start here | What to check |
| --- | --- | --- |
| What can run? | [Program](../Percolator/Conditional/Audit/Program.lean) | Only the 31 listed opcodes can succeed. The first six reuse Reward. |
| Who owns each balance? | [Settlement](../Percolator/Conditional/Audit/SettlementHistory.lean) | Read the premises on funding, matched tickets, outside liabilities and the two calls in a veto. |
| Which side wins? | [Veto](../Percolator/Conditional/Audit/Veto.lean) | Compare exact ratios and the optional endpoint tie rule. |
| Can a number be reused? | [Histories](../Percolator/Conditional/Audit/Reachable.lean) | Inspect the starting chain, proposal identity, allowed status changes and veto target. |
| Can a vetoed change take effect? | [Vetoes](../Percolator/Conditional/Audit/VetoHistory.lean) | Read the same four Incentives statements with the conditional governor. |
| When can it execute? | [Margin](../Percolator/Conditional/Audit/GovernanceMargin.lean) | Check the activation window against the distributor clock. |
| Where does rent go? | [Cleanup](../Percolator/Conditional/Audit/Cleanup.lean) | Check that each ticket or book returns its lamports to its recorded payer. |

The [operations table](../OPS.md#what-a-human-has-to-read) counts the
complete program including shared code. Relative to upstream `01a93dd3`,
counting each file once, B adds 1,911 implementation lines and 2,244
promise lines including comments. Of those promise lines, 27 are in
the common Incentives page. Both governors use the same veto and
activation statements.

The [instruction contracts](#promises-to-read)
and the [history assumptions](#what-each-history-assumes) give the full
scope. For settlement, also read the definitions of tickets and matching
in [Flow](../Percolator/Conditional/FlowProofs.lean), fills in
[Fill](../Percolator/Conditional/FillProofs.lean), deltas in
[Posting](../Percolator/Conditional/PostingProofs.lean), reserve amounts
in [Reserve](../Percolator/Conditional/ReserveProofs.lean) and the
accounting predicates in [Conservation](../Percolator/Conditional/Conservation.lean).
These definitions live outside the folders counted as promises by OPS.

## Which funds can be used?

For a Reward account, free quote is the SPL quote vault balance minus
`pendingClaims` and `activeQuote`. The latter is the pot of any ordinary
auction in progress. In this governor, `pendingClaims` includes ordinary
payouts, conditional trader balances and money committed to decisions.
A direct transfer into the vault increases free quote. A trader deposit
raises the vault balance and the obligation by the same amount.

* [StartEpoch](../Percolator/Reward/Audit/StartEpoch.lean) reads six
  accounts and requires no ordinary auction in progress. It takes its
  pot from the balance above `pendingClaims`.
* [Collect](../Percolator/Reward/Audit/Collect.lean) uses nine accounts.
  Configure the Core market to pay the claim address derived from
  `rewc` and the Reward account. This address signs the claim. The
  address derived from `rewm` and that account owns the token accounts.
  If there is nothing to collect, the instruction makes no call.
* Instructions 9 and 24 check the configured vault and commit the
  proposal and veto budgets together. A winning purchase leaves the
  sellers' quote committed until withdrawal. Unspent amounts become
  available as the corresponding holds are released. Posting a fee
  reduces the amount owed by exactly that fee.
* Instructions 11–14 require the Reward account writable. A quote
  withdrawal lowers both the vault and the obligation. COIN transfers
  leave the quote obligation unchanged.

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
7. A winning veto blocks later scheduling. If the change was already
   scheduled, the same instruction cancels it in Incentives. A replaced
   or expired action voids the veto. An inconclusive veto
   leaves the change in place. Release instructions return the held
   remainder once its applicable deadline has passed.

The [standalone Governance veto](../Percolator/Governance/Audit/Decide.lean)
uses vote counts and adjusts the original vote threshold for a fall in
supply before the veto. The [conditional veto](../Percolator/Conditional/Audit/Veto.lean)
uses the two pairs of price sums. A COIN burn does not rescale those sums.

## Where to review the program

| Opcodes | Role | Source |
| --- | --- | --- |
| 0–5 | Ordinary buyback and collection from Core | [Reward](../Percolator/RewardModule.lean) |
| 6–7 | Create a realm or proposal | [OpenRealm](../Percolator/Governance/Impl/OpenRealm.lean), [Propose](../Percolator/Governance/Impl/Propose.lean) |
| 8 | Configure the auctions | [Funding](../Percolator/Conditional/Impl/Funding.lean) |
| 9, 24 | Open decisions | [Opening](../Percolator/Conditional/Impl/Opening.lean) |
| 10–14 | Deposit and withdraw both assets | [Custody](../Percolator/Conditional/Impl/Custody.lean) |
| 15–18 | Open books, place orders, seal and combine | [Orders](../Percolator/Conditional/Impl/Orders.lean), [Batches](../Percolator/Conditional/Impl/Batches.lean) |
| 19–20 | Publish the decision and post tickets | [Settlement](../Percolator/Conditional/Impl/Settlement.lean), [Orders](../Percolator/Conditional/Impl/Orders.lean) |
| 21–23, 25 | Open, decide and release veto funds | [Veto](../Percolator/Conditional/Impl/Veto.lean), [Clock](../Percolator/Conditional/Impl/Clock.lean) |
| 26–28 | Prepare a book or ticket and cancel an unused preparation | [Preparation](../Percolator/Conditional/Impl/Preparation.lean) |
| 29–30 | Refund settled tickets and empty books | [Cleanup](../Percolator/Conditional/Impl/Cleanup.lean) |

### Temporary accounts and market close

The System Program charges the signing payer for one PDA per book or
ticket. The seeds are `BPRB` or `BPRT`, payer and a little-endian u64
nonce. The instruction contains the nonce and the key allowed to activate
the account. Only the payer can cancel an unused preparation. The operator
signs for both books in 15 and the trader signs for a ticket in 16. The
296-byte book and 144-byte ticket each keep the original payer.

Anyone may return a ticket's lamports to that payer once it has been
posted or the session is void. After settlement, the two side totals
count lots still attached to live tickets. Closing one ticket subtracts
its lots once, leaving the eight levels used for fills untouched.
Both totals must be zero before the book can be closed. These instructions
do not retire session records, positions or governance records.

Core can resolve while a decision is pending. Its own close instruction
requires empty pots and no outstanding obligations. The cross-margin and
bankruptcy buffers are excluded from buyback funds. Reward can auction
free quote after Core closes. While the market still belongs to this
Reward account, a small final pot can trade without a reserve only after
resolution, collection of every gain and collection of accrued rewards.
See the [signed cases](../scripts/conditional/test_delivery.py).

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

[OPS.md](../OPS.md) lists the 31 instructions. For each of the 25
instructions after Reward, read the necessary checks (`OnlyIf`), the
conditions for success (`Works`) and the state changes (`Effect`).
For 6 and 7, `WhoCan` states both directions in a single equivalence.
Where another program must accept a call, its conditions matter too.

| Call | Promise and scope |
| --- | --- |
| [0–5 · Reward](../Percolator/Conditional/Audit/Shared.lean) | Same call result as the original Reward dispatch on each listed opcode. |
| [5 · Collect](../Percolator/Reward/Audit/Collect.lean) | With [Core deployed](../Percolator/Reward/Audit/ClaimArrives.lean), a successful nonzero claim moves exactly the accrued amount from the DEX vault to the Reward vault. |
| [6–7 · Constructors](../Percolator/Conditional/Audit/Constructors.lean) | Realm and proposal initialization, with the shared governance record layouts. |
| [8 · Terms](../Percolator/Conditional/Audit/BooksTerms.lean) | Immutable configuration and account links. Creation requires usual rent, sufficient funds and nonexecutable payer and terms accounts. |
| [9 and 24 · Open](../Percolator/Conditional/Audit/BooksOpen.lean) | Reserve both budgets and pin the decision window. Check the two ceilings in `VirtualBid` for atoms and whole lots. |
| [10–14 · Custody](../Percolator/Conditional/Audit/Custody.lean) | Position creation, [admission](../Percolator/Conditional/Audit/CustodyWorks.lean) and SPL transfers. |
| [15, 17 and 18 · Books](../Percolator/Conditional/Audit/Books.lean) | Pair creation, clearing and aggregation. |
| [16 · Place](../Percolator/Conditional/Audit/Place.lean) | The same `Amounts` equations bind admission and the final reservation. Each outcome must cover its own principal and both fee holds. The order changes one level and records the prior size. |
| [19 · Finish](../Percolator/Conditional/Audit/Finish.lean) | [Admission and success](../Percolator/Conditional/Audit/GovernanceFinish.lean) include the signer bounds and acceptance of any required SPL burn. The burn reduces escrow and supply equally. |
| [20 · Post](../Percolator/Conditional/Audit/Post.lean) | Admission in both directions. The new position reflects the fill, the fee goes to Reward, and the ticket is consumed. |
| [21 · Challenge](../Percolator/Conditional/Audit/GovernanceStart.lean) | Start a veto against the original change. |
| [22 · Veto](../Percolator/Conditional/Audit/GovernanceVeto.lean) | [Exact comparison](../Percolator/Conditional/Audit/Veto.lean) covers both grid policies. [Success](../Percolator/Conditional/Audit/GovernanceVetoWorks.lean) requires the signer bounds and acceptance of each required call in order. |
| [23 and 25 · Release](../Percolator/Conditional/Audit/Release.lean) | Given the handler's guarded account reads, success requires a positive hold, an elapsed deadline and sufficient outstanding claims. The two writes clear the hold and subtract it from the obligations. |
| [26–28 · Preparation](../Percolator/Conditional/Audit/Preparation.lean) | Creation and cancellation by the payer. |
| [29–30 · Cleanup](../Percolator/Conditional/Audit/Cleanup.lean) | Ticket eligibility, checked side totals and return of rent. |

The [read proof](../Percolator/Conditional/ReadProofs.lean) covers all 31
dispatch rows. [Reserve independence](../Percolator/Conditional/ReserveIndependence.lean)
uses the SDK's SIMD-0460 model to vary a non-duplicate slot's growth
reserve. It preserves each guarded query's result, including failures.
This says nothing about the bytes a compiled helper can read.

The [clearing theorem](../Percolator/Conditional/ClearingProofs.lean)
uses the actual eight-tick scan. Its natural-number version requires
both depth totals to fit in a word. [Fee coverage](../Percolator/Conditional/Proofs/SealedFee.lean)
links a ticket to its submission and final book. The [conservation proof](../Percolator/Conditional/Conservation.lean)
starts from zero paired totals, accumulates actual successful plans and
allows posting in any permutation. The quote equation accounts for
the winning purchase, the released funds and the remaining veto hold.
Fees reduce the traders' balances and the total owed together. Final
position COIN plus burned COIN equals initial position COIN.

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

### What each history assumes

Start with the [two settlement promises](../Percolator/Conditional/Audit/SettlementHistory.lean).
`FinalBalances` accounts for both vaults once all receipts have been
posted, in any order. Quote obligations include user balances, the veto
hold and outside claims. COIN equals user balances plus
outside obligations. The mint supply falls by the burn at publication.
`BurnAndCancel` ties the winning veto's order flows and token balances
to the cancellation in Incentives when the same instruction does both.
Both statements enter the project axiom audit. Their
[proofs](../Percolator/Conditional/Proofs/SettlementHistory.lean) use
the following histories and assumptions.

[Book histories](../Percolator/Conditional/Audit/BooksHistory.lean)
start at an accepted pair. On each side, a submission adds its lots at
one tick and records the prior quantity. The eight levels fit because
the side total was checked on each admission. The
[selection](../Percolator/Conditional/Audit/BooksHistorySelected.lean)
relates these admissions to the sealed pair, its contribution to the
accumulators and the selected world. The history must contain all
relevant admissions and link them to the same receipts and accounts.

[Custody histories](../Percolator/Conditional/Audit/CustodyHistory.lean)
track transfers, posting and rent returns in a single session. The
[delivery lemmas](../Percolator/Conditional/Proofs/BooksHistoryDelivery.lean)
join this accounting to the actual close. They take the set of position
keys, the starting balances and the correspondence of tickets as inputs.
They do not reconstruct every session and every ordinary auction from a
fresh deployment. [Backing](../Percolator/Conditional/Audit/Backing.lean) derives both opening
holds and follows the vault balances up to publication given initial
funding and matching session fields. [Veto balances](../Percolator/Conditional/Proofs/BooksHistoryVeto.lean)
relate the winning orders to the final escrow and mint balances across
both calls.

[Governance histories](../Percolator/Conditional/Audit/Reachable.lean)
start from a deployment with no accounts of its own. The program ID is
distinct from System and SPL Token. All 31 dispatch rows, outside entries,
time and the removal of empty accounts are included. Only instruction 7
can issue a new proposal number. A realm never reuses a number. A
proposal retains its identity across status changes, and 22 can veto
only the original named by realm and number. The separate
[projection](../Percolator/Conditional/Audit/Numbering.lean) also covers
traces whose individual effects are supplied explicitly.

[Single use](../Percolator/Conditional/Audit/Reachable.lean) and the
[four veto promises](../Percolator/Conditional/Audit/VetoHistory.lean)
use the distributor's [joined history](../Percolator/Incentives/Audit/History.lean).
Each side sees an intervening instruction of the other as one or more
external steps. The governor's entry and its state predicate change.
The distributor's activation deadlines, caller obligations and outcomes
are the same as for the original governor. A veto must arrive in time.

The joined history does not model a nested call as two independent
transactions. [Instruction 22](../Percolator/Conditional/Audit/GovernanceIncentives.lean)
covers the actual CPI to a registered, linked Incentives program.
With a preceding SPL burn, the [frame proof](../Percolator/Conditional/Proofs/ReachableBurn.lean)
establishes which memory may change and the stack space available for
the next call. The target close and its rent refund describe the inner
instruction when account size changes.

The [activation window](../Percolator/Conditional/Audit/GovernanceMargin.lean)
uses the distributor's epoch length and delay. With #458 a change
scheduled in epoch E starts in E + delay + 1. The distributor proves
[TimeToVeto](../Percolator/Incentives/Audit/History.lean) independently
of the governor. Two checks apply to a new market.

* [Incentives initialization](../Percolator/Incentives/Audit/Init.lean)
  requires `2 × period ≤ delay × epoch` under #501.
* [Conditional configuration](../Percolator/Conditional/Audit/BooksTerms.lean)
  also requires `period + epoch ≤ delay × epoch`. This leaves a full
  voting period and a further epoch even on a last-slot application.

Both checks measure time in slots. The conditional governor also proves
`TwoVotingPeriodsBeforeAChange` across the distributor's joined history.
Ordinary Governance locks voting coins. Here traders post collateral for
orders and the price comparison decides the outcome. The signed
[delivery cases](../scripts/conditional/test_delivery.py) exercise
scheduling and cancellation at the two boundaries.

The guarded read statement concerns the handlers' checks. The compiler
checks optimized IR reads separately. Native certification, replay of
source proofs and a proof about the exact deployed bytes are separate
results. The project-wide axiom check covers the public sentences, with
their stated premises. It does not establish that every reachable state
meets those premises or that a caller will submit a transaction on time.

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
  Percolator.Conditional.dispatch --so build/conditional.so --kernel-proof --jobs 2 --native
```

The first check must produce and replay `dataLenBoundsChecked` for
`optProg`. If it fails, no read bound has been established by this test.
For the second, look for a kernel PASS for `certifiedElf_so` and the hash
of the exact file used in LiteSVM. Carry the applicable public statements
with `elf_carries`. The two checks answer different questions.

The workflow runs the full audit on pull requests that match its path
filters and on pushes to the listed branches with `[full-audit]` in the
head commit message. It builds the root with `lake build --wfail Percolator`
and runs `lake env lean -DwarningAsError=true scripts/AxiomAudit.lean`.
It replays the Core theorems with `bash scripts/check-kernel.sh`.
The proofs job replays the Conditional module separately.

It then runs [build-and-test.sh](../scripts/build-and-test.sh) to build the
twelve binaries, compare the ten release entries with the manifest and
run the Cargo tests. The repository requires the optimized read certificate
for TestMatcher. Two checks remain open for Conditional.

* The [native build](https://github.com/SrMessiSOL/percolator-lean/actions/runs/53044330719)
  passed and Lean replayed the source proofs. The compiler did not
  certify the optimized IR read bounds.
* The [kernel check on the exact bytes](https://github.com/SrMessiSOL/percolator-lean/actions/runs/53041901916)
  used the 189,576-byte ELF with the SHA-256 in the manifest. The checker
  stops at the combination of stack allocation and calls. The link from
  the Lean promises to this binary remains unproved.

### Signed transactions

After the full build, run the same signed cases as the workflow from
the repository root. Use a fresh virtual environment outside the checkout.

```sh
python3 -m venv "$HOME/.venvs/conditional-reward"
. "$HOME/.venvs/conditional-reward/bin/activate"
python -m pip install --only-binary=:all: solders==0.29.0
(cd scripts/conditional && python -B -m unittest -v test_svm test_delivery test_replacement test_governor test_conservation)
```

The [conservation cases](../scripts/conditional/test_conservation.py)
run the 24 orders of four receipts for each outcome, PASS and FAIL.
After each posting they reconcile both vaults and the two mint supplies.
Each user withdraws as soon as their own receipts are settled. The
[rent cases](../scripts/conditional/test_svm.py) use different payers
and check the refund after cancellation, a void decision and settlement.
