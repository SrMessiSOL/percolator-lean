import Percolator.Conditional.Proofs.BooksHistorySelected
import Percolator.Conditional.Proofs.GovernanceBurn

/-! # Reconciling the veto's winning orders after both program calls -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Conservation

/-- If veto delivery burns first, the two CPI calls must leave the escrow
and mint changed by the net COIN flow of that same order history. The
token frame and distributor linkage are those of GovernanceBurn.acceptance. -/
theorem vetoBalances (d : Audit.GovernanceVeto.Call) (s : Challenge.State) (r : Close.Result)
    (active : Audit.GovernanceBurn.Combined d s r) (frame : Audit.GovernanceBurn.TokenFrame d s r)
    (linked : pubkeyToBytes (d.key Challenge.Finish.distributor) ∈ d.linked)
    {rows : List Flow.TicketRow} (trace : Closed (Challenge.wins s) (d.key Challenge.Finish.decision)
      s.market d.c.slot s.clock.slotLimit rows) :
    (rows.map Flow.TicketRow.q).sum = (r.spend.toNat : Int) ∧
    ((d.committed.acctOrEmpty (d.key Challenge.Finish.escrow)).splAmount.toNat : Int) =
      ((d.c.acctOrEmpty (d.key Challenge.Finish.escrow)).splAmount.toNat : Int) +
        (rows.map Flow.TicketRow.c).sum ∧
    ((d.committed.acctOrEmpty (d.key Challenge.Finish.mint)).splSupply.toNat : Int) =
      ((d.c.acctOrEmpty (d.key Challenge.Finish.mint)).splSupply.toNat : Int) +
        (rows.map Flow.TicketRow.c).sum := by
  obtain ⟨debit, supply⟩ := (GovernanceBurn.acceptance d s r active frame linked).1
  obtain ⟨_, _, _, _, _, settled⟩ := active.2.1
  obtain ⟨quote, coin⟩ := chosen settled (selection _ _ _ _ _ _ trace)
  exact ⟨quote, by omega, by omega⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
