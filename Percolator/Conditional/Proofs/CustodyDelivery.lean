import Percolator.Conditional.Proofs.CustodyHistory
import Percolator.Conditional.Proofs.History
import Percolator.Conditional.Proofs.Finish

/-!
# Physical backing through publication and mixed collateral and posting histories

Successful transfers and rent refunds can occur anywhere in a posting trace. Which
receipts belong to the books is an input from the placement and sealing
history. A posted row is linked by its inputs and clock. Its outputs, the
amount burned and the changes to both vaults are derived.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyDelivery
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Conservation Percolator.Conditional.Audit.CustodyHistory
open Percolator.Conditional.Close.Finish

private theorem flows {m : Pool} {c last : Chain} {ds : List Audit.Post.Call}
    (trace : Trace m c ds last) {posted : List Flow.TicketRow} (link : History.Linked ds posted) :
    ds.map (ticketFlow false) = posted.map Flow.TicketRow.q ∧
    ds.map (ticketFlow true) = posted.map Flow.TicketRow.c := by
  induction trace generalizing posted with
  | nil =>
    cases posted
    · exact ⟨rfl, rfl⟩
    · simp [History.Linked] at link
  | transfer _ _ _ _ _ _ _ ih => exact ih link
  | clean _ _ ih => exact ih link
  | post d _ _ _ ok _ ih =>
    cases posted with
    | nil => simp [History.Linked] at link
    | cons t ts =>
      simp only [History.Linked] at link
      obtain ⟨seen, clock, rest⟩ := link
      obtain ⟨_, _, _, _, _, _, r, _, computed, update, config⟩ := Post.effect d ok
      have plan := t.ok
      rw [seen, clock] at plan
      have result := Except.ok.inj (plan.symm.trans computed)
      have priced := Flow.posted t
      rw [result, seen] at priced
      have q : ticketFlow false d = t.q := by
        unfold ticketFlow
        rw [update, config]
        exact priced.1
      have a : ticketFlow true d = t.c := by
        unfold ticketFlow
        rw [update, config]
        exact (Int.add_zero _).trans priced.2
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, q, a, (ih rest).1, (ih rest).2]
      exact ⟨rfl, rfl⟩

private theorem permSum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- At each prefix, the funds not yet posted reconcile with the physical
    vaults. For an empty pending list only the veto hold and unrelated
    liabilities remain. The same equations cover cancellation and refunds. -/
theorem balances (d : Audit.Finish.Call) (ok : d.ok) :
    ∃ (v : Close.View) (r : Close.Result),
      (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
      Audit.Finish.Amounts d.c.slot v r ∧
      (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
        (d.c.acctOrEmpty (d.key mint)).splSupply.toNat ∧
      ∀ (m : Pool) (last : Chain) (ds : List Audit.Post.Call)
        (rows posted pending : List Flow.TicketRow) (otherQuote otherCoin : Nat),
        m.market.program = d.pid → m.market.session = d.key decision → m.market.reward = d.key config →
        m.token true = d.key escrow →
        Trace m d.committed ds last → History.Linked ds posted →
        Selected v d.c.slot v.limit (gt v.prices.yes v.prices.no) rows →
        (posted ++ pending).Perm rows →
        committed m d.committed = r.committed.toNat →
        (v.committed.toNat = users m d.committed false + v.budget.toNat +
          v.veto.toNat + otherQuote ∧ v.committed.toNat ≤ held m d.committed false) →
        held m d.c true = users m d.committed true + otherCoin →
        (Audit.History.tickets ds).Nodup ∧
        ((committed m last : Int) = (users m last false : Int) +
          r.held.toNat + otherQuote + (pending.map Flow.TicketRow.q).sum ∧
          committed m last ≤ held m last false) ∧
        (held m last true : Int) =
          (users m last true : Int) + otherCoin + (pending.map Flow.TicketRow.c).sum := by
  obtain ⟨_, _, v, r, read, _, amounts, settled, _, burn⟩ := Finish.effect d ok
  refine ⟨v, r, read, amounts, burn.supply, ?_⟩
  intro m last ds rows posted pending otherQuote otherCoin _ _ _ coinKey trace link selected same
    start cashBacked coinBacked
  refine ⟨(CustodyHistory.noReplay m _ _ _ trace).1, ?_⟩
  obtain ⟨q, a⟩ := chosen settled selected
  rw [← permSum (same.map Flow.TicketRow.q), List.map_append, List.sum_append] at q
  rw [← permSum (same.map Flow.TicketRow.c), List.map_append, List.sum_append] at a
  obtain ⟨quoteFlows, coinFlows⟩ := flows trace link
  have quote := CustodyHistory.conserved m _ _ _ trace false
  have coin := CustodyHistory.conserved m _ _ _ trace true
  have burned : held m d.committed true + r.burn.toNat = held m d.c true := by
    unfold held
    rw [coinKey]
    exact burn.balance
  obtain ⟨opened, covered⟩ := cashBacked
  have pool := amounts.balance
  have within := amounts.cap
  have retained : r.held.toNat ≤ v.veto.toNat := by
    rw [amounts.held]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have enough := CustodyHistory.slackEq m _ _ _ trace
  unfold slack at enough
  rw [quoteFlows] at quote
  rw [coinFlows] at coin
  simp only [gap, Bool.false_eq_true, ↓reduceIte] at quote coin
  exact ⟨⟨by omega, by omega⟩, by omega⟩

#print axioms balances

end Percolator.Conditional.Proofs.CustodyDelivery
