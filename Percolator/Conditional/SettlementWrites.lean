import Percolator.Conditional.Program

/-!
# From conditional plans to declared writes and calls

The equalities expand the real handler projections. They specify the
destination account, all written (offset, value) words, and the action
following those stores. They cover source-level instructions and make
no assumption that a particular external program invocation succeeds.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Percolator.Conditional.SettlementWrites
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.VerifiedCpiHandler
open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT)

/-- Pair the actual destination with the ordered list seen by wordStores. -/
def written {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β)
    (i : Fin k) (v : α) (slot : UInt64) (r : β) : ι × List (UInt64 × UInt64) :=
  (h.targets i, (h.fields i v slot r).words)

/-- Both forms of opening debit the same Reward field. -/
theorem openRollover (now slot : UInt64) (v : Opening.View) (r : Opening.Plan) :
    let h := Opening.decisionHandler now
    let a := Opening.additionHandler now
    h.compute v slot = Opening.plan v slot ∧ a.compute v slot = Opening.plan v slot ∧
    written h 1 v slot r = (Opening.Decision.config, [(312, r.committed)]) ∧
    written a 1 v slot r = (Opening.Addition.config, [(312, r.committed)]) :=
  ⟨rfl, rfl, rfl, rfl⟩

open Orders.Place in
theorem place (now slot : UInt64) (v : Orders.Submission) (r : Orders.Reservation) :
    let h := Orders.placeHandler now
    h.compute v slot = Orders.reserve v slot ∧
    h.targets 0 = book ∧ h.fields 0 v slot r =
      Book.set [.totalBid r.totalBid, .totalAsk r.totalAsk]
        (addWrites v.depth (v.buy == 1) v.tick v.lots) ∧
    h.targets 1 = position ∧ h.fields 1 v slot r = Orders.positionWrites v r ∧
    h.targets 2 = ticket ∧ h.fields 2 v slot r =
      Ticket.init { book := v.bookKey, position := v.positionKey, buy := v.buy, tick := v.tick,
                    lots := v.lots, prior := r.prior, done := 0, payer := v.payer } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Orders.Post in
/-- Posting changes the two user balances and pending count, consumes
    exactly this ticket, and releases the fee from Reward's obligations. -/
theorem post (now slot : UInt64) (v : Orders.Sealed) (r : Orders.Posted) :
    let h := Orders.postHandler now
    h.compute v slot = Orders.settle v slot ∧
    written h 0 v slot r = (position, [(72, r.cash), (80, r.stock), (128, r.pending)]) ∧
    written h 1 v slot r = (ticket, [(104, 1)]) ∧
    written h 2 v slot r = (config, [(312, r.committed)]) :=
  ⟨rfl, rfl, rfl, rfl⟩

section Transfers
open Custody.Move

variable (sig : PdaSigner (Fin count)) (now slot : UInt64) (v : View) (r : Plan)
  (p : Query.Cursor (Fin count))

theorem deposits :
    let q := putQuote sig now
    let c := putCoin sig now
    q.compute v slot = transferPlan false v slot ∧
    c.compute v slot = transferPlan false v slot ∧
    written q 0 v slot r = (position, [(72, r.balance)]) ∧
    written c 0 v slot r = (position, [(80, r.balance)]) ∧
    written q 1 v slot r = (config, [(312, r.claims)]) ∧
    written c 1 v slot r = (config, [(312, r.claims)]) ∧
    q.after v slot r p = deposit.run v r p ∧ c.after v slot r p = deposit.run v r p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem withdrawals :
    let q := takeQuote sig now
    let c := takeCoin sig now
    q.compute v slot = transferPlan true v slot ∧
    c.compute v slot = transferPlan true v slot ∧
    written q 0 v slot r = (position, [(72, r.balance)]) ∧
    written c 0 v slot r = (position, [(80, r.balance)]) ∧
    written q 1 v slot r = (config, [(312, r.claims)]) ∧
    written c 1 v slot r = (config, [(312, r.claims)]) ∧
    q.after v slot r p = withdraw.run v r p ∧ c.after v slot r p = withdraw.run v r p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A deposit transfers exactly the plan amount from the user's wallet. -/
theorem depositCall :
    deposit.run v r p = (do
      TokenPrograms.classic.check (p.slot token)
      CPI.tokenTransferChecked (p.slot token) (p.slot wallet) (p.slot mint)
        (p.slot vault) (p.slot user) r.amount v.decimals) := rfl

/-- The reverse transfer uses the Reward authority and the same mint. -/
theorem withdrawalCall :
    withdraw.run v r p = (do
      TokenPrograms.classic.check (p.slot token)
      CPI.tokenTransferCheckedSigned (p.slot token) (p.slot vault) (p.slot mint)
        (p.slot wallet) (p.slot authority) r.amount v.decimals Percolator.Reward.TAG_REW_AUTH
        (AccountView.keyPtr (p.slot config)) v.bump) := rfl

end Transfers

/-- Classic SPL Burn, opcode 8 followed by eight little-endian bytes.
    Both closing paths pass the same signed account list to this call. -/
def burn {n : Nat} (escrow mint authority token : Fin n) (sig : PdaSigner (Fin n))
    (amount : UInt64) (p : Query.Cursor (Fin n)) : SolanaM Unit :=
  invokeBoundExt (.const splTokenProgId) 256 16 (p.slot token)
    (.u8 8 (.u64 amount .nil))
    (.cons escrow true false (.cons mint true false (.cons authority false true .nil)))
    (some (.checked sig)) p

theorem burnBytes {n : Nat} {α : Type} (escrow mint authority token : Fin n)
    (v : α) (slot : UInt64) (r : Close.Result) :
    let spec := Close.burnSpec (V := α) escrow mint authority token Close.Result.burn
    (spec.data v slot r).toBytes = 8 :: u64ToLeBytes r.burn ∧
    (spec.entries v slot r).list =
      [(escrow, true, false), (mint, true, false), (authority, false, true)] :=
  ⟨rfl, rfl⟩

section Original
open Close.Finish

variable (sig : PdaSigner (Fin count)) (now slot : UInt64) (v : Close.View) (r : Close.Result)

theorem original :
    let h := Close.handler sig now
    h.compute v slot = Close.settle v slot v.limit (gt v.prices.yes v.prices.no) false ∧
    written h 0 v slot r = (decision, [(200, r.outcome), (176, r.held)]) ∧
    written h 1 v slot r = (config, [(312, r.committed)]) ∧
    h.targets 2 = proposal ∧ h.fields 2 v slot r = Close.publish v r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem originalAfter (p : Query.Cursor (Fin count)) :
    (Close.handler sig now).after v slot r p = (do
      if r.burn != 0 then burn escrow mint authority token sig r.burn p) := rfl

end Original

section Veto
open Challenge.Finish

variable (sig : PdaSigner (Fin count)) (now slot : UInt64) (v : Challenge.State) (r : Close.Result)

/-- The veto persists its observed deadline and publishes both the veto
    result and the new status of the original proposal. -/
theorem veto :
    let h := Challenge.finish sig now
    h.compute v slot = Close.settle v.market slot v.clock.slotLimit (Challenge.wins v) true ∧
    written h 0 v slot r = (decision, [(200, r.outcome), (176, r.held), (160, v.clock.slotLimit)]) ∧
    written h 1 v slot r = (config, [(312, r.committed)]) ∧
    h.targets 2 = proposal ∧ h.fields 2 v slot r = Close.publish v.market r ∧
    h.targets 3 = target ∧ h.fields 3 v slot r =
      GovProposal.set [.word0 PROPOSAL (if r.outcome == 1 then VETOED else PASSED)
        v.action v.targetKind 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vetoAfter (p : Query.Cursor (Fin count)) :
    (Challenge.finish sig now).after v slot r p = (do
      if r.burn != 0 then burn escrow mint authority token sig r.burn p
      if r.outcome == 1 && v.clock.scheduled then
        if v.action == SET_RATE then (Challenge.revoke 8).toAfter v slot r p
        else if v.action == SET_WEIGHT then (Challenge.revoke 10).toAfter v slot r p
        else (Challenge.revoke 11).toAfter v slot r p) := rfl

end Veto

end Percolator.Conditional.SettlementWrites
