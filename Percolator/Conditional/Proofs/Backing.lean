import Percolator.Conditional.Audit.Backing
import Percolator.Conditional.Proofs.BooksOpen
import Percolator.Conditional.Proofs.CustodyHistory
import Percolator.Conditional.Proofs.Finish

/-! Opening consumes both caps. Before publication only the transfers
    change the physical vaults in a projected funding path. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.Backing
open LeanSVM LeanSVM.Verify Percolator.Conditional.Audit.Backing
open Percolator.Conditional.Audit.CustodyHistory Percolator.Conditional.Close.Finish

private theorem caps {m : Pool} {c : Chain} {o : Opening.View} {p : Opening.Plan}
    (start : Start m c o p) :
    p.committed.toNat = o.committed.toNat + p.budget.toNat + p.held.toNat ∧
    p.committed.toNat + o.active.toNat ≤ o.balance.toNat := by
  cases start with
  | change d ok _ _ _ seen computed =>
    obtain ⟨_, a, b, reads, plan, accounted, _⟩ := BooksOpen.decisionEffect d ok
    obtain rfl : a = o := Except.ok.inj (reads.2.2.2.symm.trans seen.2.2.2)
    have x := (BooksOpen.plan_iff _ _ _).mpr plan
    have y := (BooksOpen.plan_iff _ _ _).mpr computed
    obtain rfl : b = p := Except.ok.inj (x.symm.trans y)
    exact accounted.2.2
  | addition d ok _ _ _ seen computed =>
    obtain ⟨_, a, b, reads, plan, accounted, _⟩ := BooksOpen.additionEffect d ok
    obtain rfl : a = o := Except.ok.inj (reads.2.2.2.symm.trans seen.2.2.2)
    have x := (BooksOpen.plan_iff _ _ _).mpr plan
    have y := (BooksOpen.plan_iff _ _ _).mpr computed
    obtain rfl : b = p := Except.ok.inj (x.symm.trans y)
    exact accounted.2.2

private theorem steady {m : Pool} {a b : Chain} (path : FundingPath m a b) (coin : Bool) :
    gap m a coin = gap m b coin := by
  induction path with
  | transfers calls =>
    have h := CustodyHistory.conserved m _ _ [] calls coin
    simpa only [List.map_nil, List.sum_nil, Int.add_zero] using h
  | unchanged vaults wallets claims =>
    unfold gap
    rw [vaults, wallets, claims]
  | append _ _ l r => exact l.trans r

private theorem funded {m : Pool} {a b : Chain} (path : FundingPath m a b) :
    slack m b = slack m a := by
  induction path with
  | transfers calls =>
    have h := CustodyHistory.slackEq m _ _ [] calls
    rw [List.map_nil, List.sum_nil] at h
    exact h.trans (Int.add_zero _)
  | unchanged vaults wallets claims =>
    unfold slack
    rw [vaults, claims]
  | append _ _ l r => exact r.trans l

theorem atPublication : AtPublication := by
  intro m d v c o p quote stock ok _ _ _ _ initial path away budget veto observed
  obtain ⟨_, _, a, r, _, _, _, _, wrote, _⟩ := Finish.effect d ok
  have kept : ∀ k, k = m.token false ∨ k ∈ m.market.positions →
      d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    intro k key
    have h := away k key
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    refine wrote.others k ?_ ?_
    · simp only [Audit.Finish.changes, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (e | e | e)
      · exact h (.inl e)
      · exact h (.inr (.inl e))
      · exact h (.inr (.inr (.inl e)))
    · split
      · exact fun e => h (.inr (.inr (.inr (by simpa using e))))
      · exact List.not_mem_nil
  have unchanged : ∀ coin, users m d.committed coin = users m d.c coin := by
    intro coin
    unfold users
    refine congrArg List.sum (List.map_congr_left fun k member => ?_)
    rw [kept k (.inr member)]
  have cashSame : held m d.committed false = held m d.c false := by
    unfold held
    rw [kept _ (.inl rfl)]
  obtain ⟨amount, covered⟩ := caps initial.start
  have room := funded path
  unfold slack at room
  have q := steady path false
  have b := steady path true
  have cash := initial.cash
  have coins := initial.coins
  have stored := initial.claims
  have vault := initial.vault
  simp only [gap, Bool.false_eq_true, ↓reduceIte] at q b
  rw [cashSame, unchanged, unchanged, budget, veto, observed]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

#print axioms atPublication
end Percolator.Conditional.Proofs.Backing
