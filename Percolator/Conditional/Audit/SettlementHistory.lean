import Percolator.Conditional.Audit.Backing
import Percolator.Conditional.Audit.BooksHistorySelected
import Percolator.Conditional.Audit.GovernanceIncentives

/-! # What remains in the vaults when a decision ends

Follow one funded session. Other liabilities stay fixed. The book history
identifies the receipts, and the custody history includes every transfer,
posting and rent refund in scope. Match each posting by its inputs and slot.
No final balance, fee, burn or uniqueness of posted ticket keys is assumed.
-/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Percolator.Conditional.Audit.SettlementHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.CustodyHistory
open Percolator.Conditional.Close.Finish

def SameInputs (ds : List Post.Call) (posted : List Flow.TicketRow) : Prop :=
  ds.map (fun d => (Post.observed d, d.c.slot)) = posted.map (fun t => (t.v, t.slot))

/-- Once every receipt has been posted in any order, quote covers the
positions, Reward including collected fees, the remaining veto hold and
outside liabilities exactly. COIN covers the positions and outside
liabilities. The supply fell by the winning burn at publication. -/
def FinalBalances : Prop := ∀ d : Finish.Call, d.ok →
  ∃ (v : Close.View) (r : Close.Result),
    (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
    Finish.Amounts d.c.slot v r ∧
    (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
      (d.c.acctOrEmpty (d.key mint)).splSupply.toNat ∧
    ∀ (m : Pool) (last : Chain) (ds : List Post.Call) (rows posted : List Flow.TicketRow)
      (otherQuote otherCoin : Nat) (c : Chain) (o : Opening.View) (p : Opening.Plan),
      m.market.program = d.pid → m.market.session = d.key decision → m.market.reward = d.key config →
      m.token true = d.key escrow →
      Backing.FundedAtOpen m c o p otherQuote otherCoin → Backing.FundingPath m c d.c →
      Backing.Outside m d → v.budget = p.budget → v.veto = p.held → v.available.toNat = free m d.c →
      BooksHistory.Closed (gt v.prices.yes v.prices.no) m.market.session v d.c.slot v.limit rows →
      Trace m d.committed ds last → SameInputs ds posted → posted.Perm rows →
      (History.tickets ds).Nodup ∧
      held m last false = users m last false + free m last + r.held.toNat + otherQuote ∧
      held m last true = users m last true + otherCoin

open Percolator.Conditional.Audit.GovernanceIncentives

/-- When a winning veto burns COIN and cancels a scheduled change, the
same committed call accounts for the winning orders and the cancellation.
The SPL frame and the identity of the deployed distributor are explicit.
For a new target, the close and rent refund describe the inner call. -/
def BurnAndCancel : Prop := ∀ (d : GovernanceVeto.Call) (s : Challenge.State)
    (r : Close.Result) (rows : List Flow.TicketRow),
  GovernanceBurn.Combined d s r → GovernanceBurn.TokenFrame d s r → Registered d →
  BooksHistory.Closed (Challenge.wins s) (d.key Challenge.Finish.decision) s.market
    d.c.slot s.clock.slotLimit rows →
  (rows.map Flow.TicketRow.q).sum = (r.spend.toNat : Int) ∧
  ((d.committed.acctOrEmpty (d.key Challenge.Finish.escrow)).splAmount.toNat : Int) =
    ((d.c.acctOrEmpty (d.key Challenge.Finish.escrow)).splAmount.toNat : Int) +
      (rows.map Flow.TicketRow.c).sum ∧
  ((d.committed.acctOrEmpty (d.key Challenge.Finish.mint)).splSupply.toNat : Int) =
    ((d.c.acctOrEmpty (d.key Challenge.Finish.mint)).splSupply.toNat : Int) +
      (rows.map Flow.TicketRow.c).sum ∧
  ((GovernanceVeto.opcode s = 8 ∧ RateCancelled d) ∨
   (GovernanceVeto.opcode s = 10 ∧ WeightCancelled d) ∨
   (GovernanceVeto.opcode s = 11 ∧ AdditionCancelled d))

end Percolator.Conditional.Audit.SettlementHistory
