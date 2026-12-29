# Genesis, Reward auctions and proposal execution

The development entry point is `Percolator.Futarchy.Genesis.dispatch`. It reuses the
[slot-based market](futarchy-live.md) under one program ID. Its opcodes 6 and 11
replace both unguarded entry points. The other standalone binaries are test targets.
Existing 160-byte decisions need a fresh deployment or a migration before using
this layout. Opening now takes 20 accounts. Older 192-byte and
240-byte plans are incompatible with the 224-byte layout. No migration
or on-chain upgrade is included.

See [the integration review](futarchy-integration.md) for current bounds
evidence, the limits of the history proof and remaining release work.

## What participants sign

Before the first deposit, inspect the realm, program IDs, mints, both reserve
pools, calendar and vault authorities. The DAO signs the book. It chooses
the external programs. A valid address under an arbitrary program ID does
not attest to the code deployed there. Use the pinned programs for tests.

| Account | Bytes | Purpose |
| --- | ---: | --- |
| GGEN | 536 | Initial supply, remaining claims, nominal capital, votes, windows, winner, mints and account bindings |
| GBAL | 200 | One ballot per book and signer, with two reserve amounts and receipt addresses |
| GPLN | 224 | Allocation sum, LP allotment, support, admission and fee in basis points, quote target, emissions and LP quote vault |
| GROW | 80 | One immutable allocation and its claimed flag |
| FLCK | 144 | One sponsor's refundable COIN ticket for one decision |
| FDEC | 168 | Timed decision with aggregate locked COIN at byte 160 |

All amounts are integer token atoms. All times are Solana slots. Each row
below names the handler in [the combined entry](../Percolator/FutarchyGenesisModule.lean).
Account order is defined by the corresponding Lean `accounts` declaration.

| Op | Handler | Effect |
| --- | --- | --- |
| 20, 23 | openRealm, beginGenesis | Bind the governance realm, the whole initial COIN supply held in the Genesis vault, the Incentives mint PDA, both INSP pools and the Reward auction for one market |
| 24, 25 | submitPlan, allocate | Set the terms and append signed positive allocations, including a single allocation for the LP. The last row must bring the sum to exactly the initial supply |
| 26, 27 | registerBallot, fund | Create the canonical ballot PDA, transfer quote and deposit into Insurance or Buffer in the same transaction as voting credit |
| 28, 29 | back, retract | Use the full nominal balance across both pools. Retract before changing plans or depositing again |
| 30 | elect | Confirm the winning plan during the confirmation window. Anyone can submit it |
| 31, 32 | claimCoin, expire | Pay one row once or burn the unclaimed remainder after the deadline |
| 40 | startEmissions | Activate the elected schedule and both Incentives targets atomically after the LP receives COIN |
| 6 | install | Check the paid LP row, elected fee, both vault addresses and the elected COIN and quote amounts |
| 16, 21, 17 | configure, propose, issue | Configure the clock, submit a governance action and create its decision |
| 34, 35 | lock, unlock | Deposit or fully refund an individual support ticket |
| 11 | activate | Check the aggregate threshold and start the existing half-reserve PASS/FAIL market atomically |
| 36–39 | request, withdraw, forfeit, cancelExit | Use the Insurance withdrawal queue and the remaining value of each receipt |
| 42–44 | checkpoint, submitScore, collectReward | Register one ballot receipt, submit its score and collect COIN under Incentives epoch rules |
| 45–47 | applyRate, applyWeight, addTarget | Apply a settled decision to the elected Incentives distributor |
| 48–50 | revokeRate, revokeWeight, revokeTarget | Cancel a pending change after a successful veto and op 1 |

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

### Elected emissions

Derive `ginc` from the book under Genesis and `incm` from that distributor
under Incentives. Hand mint authority to `incm` before opening the book.
After the elected LP row is paid, anyone can submit op 40 with the payer's
signature. Transfer the missing rent for a 208-byte distributor to `ginc`
in the same transaction. The program allocates and assigns it, initializes
the winner's curve, then registers Insurance and Buffer. Failure of either
registration rolls back the transaction, including the rent transfer.
The activation slot starts the schedule. The other initial claims keep
their own deadline. No additional COIN enters the initial allocation.

Op 40 creates each target PDA under Incentives with seeds
`[b"inct", distributor, reserve]`. Open the epoch pool for each target while
its epoch is current. Use **Incentives** op 1 followed by the little-endian
u64 epoch number, `(slot − genesisSlot) // epochSlots`. Pass the writable
distributor, writable target, writable pool, signing writable payer and System
program in that order. The pool PDA uses `[b"incp", target, LE64(epoch)]`.
The payer covers rent. Opening a pool sets its cap without minting COIN.

For a ballot-owned receipt, the voter signs **Genesis** ops 42, 43 and 44.
The ballot PDA signs the calls to Incentives on the voter's behalf.

1. For op 42, supply any missing rent for the 160-byte Incentives checkpoint
   with seeds `[b"incc", distributor, receipt]`. Another wallet can pay.
2. Submit scores with op 43 before the end of the epoch plus
   `epochSlots // 2` slots. Its one-byte flag is normally zero. A value
   of one explicitly permits forfeiting a previous unclaimed score.
3. At or after that boundary, op 44 pays into the owner's COIN account.
   A voter can exit after submitting a score and collect it later. A
   withdrawn receipt alone does not establish a score retroactively.

When requesting a queued exit during the grace period, submit the completed
epoch's score **before** requesting withdrawal. Send op 43 and then op 36
in one transaction for the receipt. Queued shares are excluded when the
score is computed. The [upstream issue](https://github.com/aeyakovenko/percolator-lean/issues/459)
explains the ordering. If submission fails, the atomic request also fails.
The holder can still choose to exit separately. The signed tests cover
both reserves and rollback when the second instruction fails.

### Core fees and COIN auctions

For a new Core market, route the entire `rewardAccrued` balance to the
[original Reward program](../Percolator/RewardModule.lean). There is no
LP allocation, swap or Genesis fee signer along this path. An auction can
run without Genesis, a voted plan or a spot pool. The existing PASS/FAIL
market in this fork has a separate COIN allocation and needs independently
supplied quote liquidity for installation. It receives no Core trading
fees. The elected spot trading fee is a separate setting.

1. Choose the 336-byte `REWM` config address before creating the market.
   Set its immutable Core `rewardRecipient` to the canonical PDA for
   `[b"rewm", config]` under Reward. Existing markets with a different
   recipient cannot switch to this route in place.
2. Invoke **Reward** op 0 with the Core program, DEX, market, authority,
   quote mint, empty quote vault, COIN mint, empty COIN escrow and classic
   SPL Token program after the signing config. Both token accounts belong
   to the Reward authority. The config signer supplies the epoch length,
   minimum quote batch, initial rate and minimum rate under Reward's own
   bounds. The rates use COIN atoms per quote atom scaled by 1,000,000.
   The examples in the tests set no deployment defaults.
3. At Genesis opening, append five read-only accounts to op 23 in order.
   Supply the Reward config, Reward program, Core market, Reward authority
   and Core program. [The opening checks](../Percolator/Futarchy/Impl/GenesisFees.lean)
   bind the config and market owners, DEX, market address and generation,
   both reserve authorities, quote mint, COIN mint and fee recipient.
   The entry verifies the canonical Reward PDA. The realm must verify
   deployment identities before signing.
4. Anyone can start a batch with **Reward** op 1 and a fresh signing
   epoch account. Reward signs Core op 21 for all fees accrued then.
   It adds prior rollover, subject to its virtual bid cap. Excess waits
   for a later epoch. A live or winding-down market still needs a full
   minimum batch. New fees during an auction wait in Core.
5. **Reward** op 2 escrows irrevocable COIN bids before the end slot.
   At or after that slot, op 3 burns the sum of real bids. The virtual
   bid takes no tokens. A bidder signs op 4 to collect USDC once per
   receipt. Claims may outlive the market or another auction.

For pot `P`, total bids `B` and virtual bids `V`, settlement reserves
`floor(P × B / (B + V))` for claims when there are bids. A receipt for
`b` gets `floor(P × b / (B + V))`. The unreserved balance rolls into a
later auction. Without bids there is no burn and the full pot rolls over.
Individual rounding can leave a residual in `pendingClaims` after the
last claim. It stays in Reward under the original rules. Routing 100%
of fees to Reward does not guarantee immediate spending or a bidder.

### Resolving and closing Core

Wind down and resolve the flat market with Core ops 14 and 16 when eligible.
Finish any active epoch, then start another if fees are still in Core.
After resolution, a positive amount below the batch minimum can be
auctioned with zero virtual bids. Reward also applies that rule to a final
single atom. Core op 26 checks the resolved state and requires zero active
legs, realized pool, positive PnL, Insurance, Buffer and accrued rewards.
Once the checks pass, closing returns the market rent to `rentTo`.
Reward can settle, pay claimants and auction its rollover even after Core
has closed the market account.

An initial deposit can leave 1,000 permanently locked shares in **each**
reserve. In an unimpaired pool these back 1,000 quote atoms after all user
receipts exit. Either positive cash balance keeps the market resolved and
blocks op 26 with `Custom(119)`. The account rent remains locked too.
There is no sweep, recipient or reallocation of that cash in this fork.
See [the upstream discussion of the unresolved beneficiary](https://github.com/aeyakovenko/percolator-lean/issues/395#issuecomment-8052372907).

### Independent futarchy liquidity

The fourth account of Genesis op 24 is the plan's quote vault. The plan
stores its key at byte 192. The 89-byte instruction carries eleven u64
terms. The previous reserve floor arguments and opcode 41 are retired.
The elected LP COIN row, quote target and the checks on both vaults in
op 6 remain in force. A pool with insufficient quote cannot be installed.
Auction availability does not depend on this step.

### Proposal admission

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

### Minimum time for a veto

For new plans op 24 now requires a fifth, read-only account, the book's
`GVRL` realm. The program reads its immutable voting period. The proposer
cannot supply a shorter period.
The check applies at plan submission. It does not migrate existing accounts.

Let `P` be the realm's voting period in slots, `L` the epoch length and
`D` the activation delay in epochs. A plan is admissible only if
`(D − 2) × L ≥ P`. Equivalently the minimum delay is `ceil(P / L) + 2`.
The plan also checks that the distributor's application span fits in a u64.

Incentives counts from the start of the epoch in which someone applies
the approved change. Even with only one slot left in that epoch, a full
voting period and an extra epoch fit before activation. The margin covers
the time spent opening and executing a veto. It cannot guarantee that
sponsors lock enough COIN, that a market has liquidity or that anyone
submits the transactions.

For example, with 60 slots per vote and 10 slots per epoch, the minimum
delay is eight epochs. If epoch zero starts at slot 40 and op 45 runs in
slot 109, the change becomes effective in slot 180. A veto opened at 109
ends at 169. Its cancellation can still execute in slot 179. Slot 180 is
too late. These are test parameters.

### Executing a decision

1. Seal both TWAPs with op 19. Resolve the decision with op 0. The execution
   instructions require a covered, gap-free PASS for this exact pool, realm,
   proposal key, proposal ID and deadline. The first valid ID is zero.
2. Refund tickets and release the LP independently. Releasing the LP clears
   its current decision pointer. The settled decision retains the pool key.
   An expired or unaffordable action cannot prevent release.
3. Submit the appropriate one-byte instruction below. Anyone may pay the
   rent. The program takes the action and economic terms from the stored
   proposal. It cannot forward a caller-selected instruction or sign as the DAO.
4. Inspect the pending change and activation epoch in the original distributor.
   Opening a pool for the effective epoch reveals the actual budget. Applying
   a proposal does not mint tokens.

The first five accounts are always the Genesis book, settled decision,
approved proposal, writable distributor and Incentives program, in that
order. In rows 48–50 the approved proposal and decision refer to the veto.
Append the following accounts in order. W means writable and S means signer.
All other accounts are read-only.

| Genesis | Approved action | Remaining accounts | Incentives |
| --- | --- | --- | --- |
| 45 | Change the emission rate | applied marker W, payer WS, System | 4 |
| 46 | Change an existing target weight | applied marker W, payer WS, System, target W | 12 |
| 47 | Add a target | payer WS, System, target W, rewarded account | 9 |
| 48 | Veto a pending rate | original proposal | 8 |
| 49 | Veto a pending weight | original proposal, target W | 10 |
| 50 | Veto a pending addition | original proposal, target W, original rent payer W | 11 |

For op 21, action 2 specifies a rate in basis points. Action 1 names the
existing `inct` account in `targetKey`. Action 0 instead names the rewarded
account and supplies the receipt program, kind and weight. Incentives derives
the target with `[b"inct", distributor, rewarded]`. Adding a target requires
a free seat and sufficient reserved weight. A reduction can release weight
when the new epoch pool opens. The existing 10,000 bps ceiling still applies.

Submit the change strictly before `votingEnd + (D + 2) × L`. The
effective epoch is the epoch of application plus `D`, regardless of when
the market settled. Incentives owns the pending fields and proposal ordering.
A newer change to the same setting can supersede an older pending change.
The applied marker for ops 45 and 46 uses `[b"inca", distributor, proposal]`.
Incentives op 7 returns its rent once the application window has closed.
For op 47 the target itself records the addition.

To veto, submit action 3 with the original proposal key in `targetKey` and
its proposal ID in `newValue`. Win a separate decision. If the original
action was never applied, op 1 alone marks it vetoed and stops application.
For a pending change, send op 1 and op 48, 49 or 50 **in the same transaction**.
The second instruction checks the veto and the original proposal, then
asks Incentives to cancel the matching pending change. A late cancellation
fails and rolls back both instructions. Sending op 1 alone does not undo an
existing pending change. A veto cannot reverse an activated change.

These routes reuse the public [Incentives entry](../Percolator/IncentivesModule.lean).
It also accepts a valid governance record directly. The extra decision
checks describe the Genesis routes. They do not change the external
program or create a new execution registry.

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
| LP quote vault empty, Core accrues 10,000, holders bid 3,000 and 7,000 | All 10,000 fees enter Reward. The burn is 10,000 COIN atoms. Claims pay 1,500 and 3,500. Rollover is 5,000. |
| No LP accounts, no reserve deposits, 10,000 fees | Core closes after collection. Two auctions burn 10,001 COIN atoms. Both receipts pay after closure. |
| Empty auction followed by two bids of one atom each | All 10,000 roll over initially. In the second auction the two claims pay one each and one atom stays pending due to rounding. |
| 4,000 accrued below a 6,000 minimum | Opening fails when active and winding down. Resolution permits an auction with zero virtual bids. |
| Each reserve separately and both together after full user exits | Reward collects the fees. Each funded reserve retains 1,000 atoms. Closure fails even when the final auction has paid out. |
| Voter submits Insurance and Buffer scores, then exits before payment | The voter collects 3,000 and 7,000 COIN atoms once. The initial LP balance stays unchanged. |
| 10,000,003 outstanding COIN and a 100 bps threshold | 100,000 locked atoms fall short. A second sponsor can supply the last atom. |
| 4,000,000 atoms burned before activation | The same threshold now requires 60,001 atoms. Each ticket can be refunded once under the activation rules. |
| Veto vote of 60 slots, 10 slots per epoch | Delay 7 is rejected. Delay 8 is accepted. Substituting a different realm with a shorter period fails. |
| Approved rate, existing weight or new Insurance target | Only the first application succeeds. The effective cap reflects the approved value from the activation epoch. |
| FAIL, expired PASS or weight sum of 10,001 bps | The distributor remains unchanged. The LP is released and the sponsor recovers the ticket. |
| Two consecutive votes on the same LP | Each pending change can be vetoed through the last slot before activation. At activation the two-instruction transaction rolls back. |

The [execution promises](../Percolator/Futarchy/Audit/Execution.lean) specify
the accepted decision, the original proposal named by a veto and the exact
instruction sent on each route. [GenesisVetoMargin](../Percolator/Futarchy/Audit/GenesisVote.lean)
quantifies over every possible slot offset within the application epoch.

## Reproduce

Use the repository lockfile and the compiler built from it. Place the exact
Core, Insurance and Incentives binaries listed in `programs.json` in `build/`.
Build Reward as below. The harness verifies all four external program hashes.

```sh
mkdir -p build
lake build --wfail Percolator.FutarchyGenesisModule Percolator.Verify.ImplCheck.FutarchyGenesis
lake build --wfail Percolator.Futarchy.Proofs.GenesisHistory \
  Percolator.Futarchy.Proofs.GenesisFunding Percolator.Futarchy.Proofs.GenesisOpen \
  Percolator.Futarchy.Proofs.GenesisEmissions Percolator.Futarchy.Proofs.GenesisRewards \
  Percolator.Futarchy.Proofs.GenesisFees Percolator.Futarchy.Proofs.GenesisVote \
  Percolator.Futarchy.Proofs.GenesisMarkets Percolator.Futarchy.Proofs.Execution
lake build --wfail Percolator.RewardModule
lake build lean-svm:lean-svm
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build \
  Percolator.RewardModule Percolator.Reward.Handlers.dispatch \
  -o build/reward_module.so --certify
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build \
  Percolator.FutarchyGenesisModule Percolator.Futarchy.Genesis.dispatch \
  -o build/futarchy_genesis.so --certify
python3 -m pip install solders==0.29.0
python3 -B scripts/test_futarchy_genesis.py --build build -v
```

<details>
<summary>Replay a burn between a proposal and admission to a PASS/FAIL market</summary>

Run from the repository root with the same build. A 10,000-atom burn reduces
the live supply from 10,000,003 to 9,990,003. The proposed action keeps its
original snapshot. At a 100 bps threshold, admission requires 99,901 atoms.
The proposal can still pass and execute once. This separate smoke test uses
the same signed LiteSVM helpers as the suite.

```sh
python3 -B - <<'PY'
from scripts.test_futarchy_genesis import Cycle, Genesis, LP_COIN, SUPPLY, TARGET, bank, word

g = Genesis(trade_fee_bps=20)
t, a, owner = g.t, g.auction, g.voters[0]
g.deposit(owner, 0, 100_000)
row = g.append(g.lp_vault, LP_COIN)
holder = g.append(owner, SUPPLY - LP_COIN)
g.vote(owner)
g.seal()
g.claim(row)
g.claim(holder)
t.send(g.emission_rent(), g.activate_emissions_ix(row))
g.install(row)
g.propose(action=2, value=7_500, target=g.distributor)
pool = t.data(t.pool)
assert bank.trade_round_trip(t, g.ctx, 2_500_000) == 10_000
a.start()
bid = a.bid(owner, g.wallets[owner], 10_000)
t.vm.warp_to_slot(a.end)
assert a.settle() == 5_000
assert a.claim(owner, bid, t.wallet(g.quote, owner)) == 5_000
assert t.data(t.pool) == pool and t.balance(t.vaults[1]) == TARGET
assert word(t, t.proposal_key, 128) == SUPPLY
assert word(t, g.coin, 36) == SUPPLY - 10_000
Cycle()._settle_action(g, owner)
call = g.execute_ix()
t.send(call)
t.reject(call)
assert t.balance(a.quote_vault) == 5_000 and word(t, g.ctx.market, 368) == 100_000
print("PASS executed once after a Reward burn")
PY
```

</details>

The Lean promises live in [Audit](../Percolator/Futarchy/Audit). Machine proofs
live in [Proofs](../Percolator/Futarchy/Proofs). Signed LiteSVM transactions
exercise the external token and reserve programs. The Lean arithmetic and
handler promises do not model those external programs' execution. Source DSL
bounds, compiler refinement and the separate IR read-bounds checker are
distinct checks. The compiler certified refinement for the
322,440-byte Genesis ELF and the original 36,000-byte Reward ELF. The
separate optimized IR read-bounds check reported `NOT CERTIFIED` for
both programs. See the [compiler output](https://github.com/SrMessiSOL/percolator-lean/actions/runs/52461769875)
and the [full fork validation](https://github.com/SrMessiSOL/percolator-lean/actions/runs/52462424845).

| Program | SHA-256 |
| --- | --- |
| Genesis | `a8d177a907a858b4022b0b4000fba1210ec163e2abeeca9aec3a82061b7f3724` |
| Reward | `d0970ab7608bfe1326b337cec8d3e7019d5d57d1bd511ddeb4d05be875ceeb20` |
