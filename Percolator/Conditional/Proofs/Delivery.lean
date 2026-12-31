import Percolator.Conditional.Proofs.Finish
import Percolator.Conditional.Proofs.History

/-! # From a successful original decision through any posting prefix

The burn and changes of the escrow and mint come from the closing call.
The per-position changes come from accepted calls of op 20. The remaining
hypotheses identify the opening ledger and the full set of paired tickets.
Only this session posts during the trace. The quote vault need not be
passed to either instruction.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Delivery
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Conservation
open Percolator.Conditional.Audit.History
open Percolator.Conditional.Proofs.History
open Percolator.Conditional.Close.Finish

/-- A successful publication determines what happened to supply and escrow.
    The same amounts reconcile with all orders and every posting prefix.
    In particular, the prefix equations do not assume that an SPL burn
    was accepted, or that each posting credited the correct user balances. -/
theorem balances (d : Audit.Finish.Call) (ok : d.ok) :
    ∃ (v : Close.View) (r : Close.Result),
      (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
      Audit.Finish.Amounts d.c.slot v r ∧
      (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
        (d.c.acctOrEmpty (d.key mint)).splSupply.toNat ∧
      ∀ (m : Market) (last : Chain) (ds : List Audit.Post.Call)
        (rows posted pending : List Flow.TicketRow) (quoteVault otherQuote otherCoin : Nat),
        m.program = d.pid → m.session = d.key decision → m.reward = d.key config →
        Posted m d.committed ds last → Linked ds posted →
        Selected v d.c.slot v.limit (gt v.prices.yes v.prices.no) rows →
        (posted ++ pending).Perm rows →
        (ledger m d.committed).committed = r.committed →
        (v.committed.toNat = (ledger m d.committed).cash + v.budget.toNat +
          v.veto.toNat + otherQuote ∧ v.committed.toNat ≤ quoteVault) →
        (d.c.acctOrEmpty (d.key escrow)).splAmount.toNat = (ledger m d.committed).stock + otherCoin →
        (tickets ds).Nodup ∧
        (((ledger m last).committed.toNat : Int) = ((ledger m last).cash : Int) +
          r.held.toNat + otherQuote + (pending.map Flow.TicketRow.q).sum ∧
          (ledger m last).committed.toNat ≤ quoteVault) ∧
        ((d.committed.acctOrEmpty (d.key escrow)).splAmount.toNat : Int) =
          ((ledger m last).stock : Int) + otherCoin + (pending.map Flow.TicketRow.c).sum := by
  obtain ⟨_, _, v, r, read, _, amounts, settled, _, burn⟩ := Finish.effect d ok
  refine ⟨v, r, read, amounts, burn.supply, ?_⟩
  intro m last ds rows posted pending quoteVault otherQuote otherCoin _ _ _ trace link
    selected same start cashBacked coinBacked
  exact ⟨(once m _ _ _ trace).1,
    inFlight settled selected same (posts trace link) start cashBacked coinBacked burn.balance⟩

#print axioms balances

end Percolator.Conditional.Proofs.Delivery
