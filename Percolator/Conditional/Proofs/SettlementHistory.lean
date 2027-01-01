import Percolator.Conditional.Audit.SettlementHistory
import Percolator.Conditional.Proofs.BooksHistoryDelivery
import Percolator.Conditional.Proofs.BooksHistoryVeto
import Percolator.Conditional.Proofs.GovernanceIncentives

/-! # From the prefix equations to fully settled accounts -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.SettlementHistory
open Percolator.Conditional.Audit.SettlementHistory

private theorem matchInputs {ds : List Audit.Post.Call} {posted : List Flow.TicketRow}
    (same : SameInputs ds posted) : History.Linked ds posted := by
  unfold SameInputs at same
  induction ds generalizing posted with
  | nil =>
    cases posted with
    | nil => simp [History.Linked]
    | cons => simp at same
  | cons d ds ih =>
    cases posted with
    | nil => simp at same
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      simp only [History.Linked]
      exact ⟨same.1.1.symm, same.1.2.symm, ih same.2⟩

theorem finalBalances : FinalBalances := by
  intro d ok
  obtain ⟨v, r, read, amounts, burn, balances⟩ := BooksHistory.vaultBalances d ok
  refine ⟨v, r, read, amounts, burn, ?_⟩
  intro m last ds rows posted quote coin c o p program session reward vault
    funded path outside budget veto observed closed trace same perm
  have allRows : (posted ++ []).Perm rows := by simpa only [List.append_nil] using perm
  obtain ⟨once, ⟨cash, covered⟩, stock⟩ := balances m last ds rows posted [] quote coin
    program session reward vault trace (matchInputs same) closed allRows c o p
    funded path outside budget veto observed
  simp only [List.map_nil, List.sum_nil, Int.add_zero] at cash stock
  exact ⟨once, ⟨by omega, covered⟩, by omega⟩

theorem burnAndCancel : BurnAndCancel := by
  intro d s r rows active registered closed
  have frame := ReachableBurn.observedFrame active.2.1
  obtain ⟨spent, escrow, supply⟩ := BooksHistory.vetoBalances d s r active frame registered.1 closed
  exact ⟨spent, escrow, supply,
    GovernanceIncentives.effect d s r (.inr active) registered⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.SettlementHistory."

end Percolator.Conditional.Proofs.SettlementHistory
