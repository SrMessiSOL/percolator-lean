import Percolator.Conditional.Audit.BooksOpen
import Percolator.Conditional.Audit.CustodyHistory
import Percolator.Conditional.Audit.Finish

/-! # From the two holds to the first posting

Follow transfers in one session up to publication. Book operations and
time may intervene if they leave the two assets, users' balances and
outstanding claims untouched. Other sessions' backing is counted separately.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Backing
open LeanSVM LeanSVM.Verify Percolator.Conditional.Audit.CustodyHistory
open Percolator.Conditional.Close.Finish

inductive FundingPath (m : Pool) : Chain → Chain → Prop where
  | transfers {a b} (calls : Trace m a [] b) : FundingPath m a b
  | unchanged {a b} (vaults : ∀ coin, held m b coin = held m a coin)
      (wallets : ∀ coin, users m b coin = users m a coin)
      (claims : committed m b = committed m a) : FundingPath m a b
  | append {a b c} (l : FundingPath m a b) (r : FundingPath m b c) : FundingPath m a c

inductive Start (m : Pool) : Chain → Opening.View → Opening.Plan → Prop where
  | change (d : BooksOpen.Change) {o p} (ok : d.ok)
      (program : m.market.program = d.pid) (session : m.market.session = d.key Opening.Decision.decision)
      (reward : m.market.reward = d.key Opening.Decision.config)
      (read : BooksOpen.Observed d Opening.decisionHandler o)
      (computed : BooksOpen.Funded o d.c.slot p) : Start m d.committed o p
  | addition (d : BooksOpen.AddTarget) {o p} (ok : d.ok)
      (program : m.market.program = d.pid) (session : m.market.session = d.key Opening.Addition.decision)
      (reward : m.market.reward = d.key Opening.Addition.config)
      (read : BooksOpen.Observed d Opening.additionHandler o)
      (computed : BooksOpen.Funded o d.c.slot p) : Start m d.committed o p

structure FundedAtOpen (m : Pool) (c : Chain) (o : Opening.View) (p : Opening.Plan)
    (quote stock : Nat) : Prop where
  start : Start m c o p
  claims : committed m c = p.committed.toNat
  vault : held m c false = o.balance.toNat
  cash : o.committed.toNat = users m c false + quote
  coins : held m c true = users m c true + stock

def Outside (m : Pool) (d : Finish.Call) : Prop :=
  ∀ k, k = m.token false ∨ k ∈ m.market.positions →
    k ∉ [d.key decision, d.key config, d.key proposal, d.key escrow, d.key mint]

/-- The opening balance, recorded budgets and intervening transfers
    suffice for the two physical backing premises of settlement. -/
def AtPublication : Prop := ∀ (m : Pool) (d : Finish.Call) (v : Close.View) (c : Chain)
    (o : Opening.View) (p : Opening.Plan) (quote stock : Nat),
  d.ok → (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v →
  m.market.program = d.pid → m.market.session = d.key decision → m.market.reward = d.key config →
  FundedAtOpen m c o p quote stock → FundingPath m c d.c → Outside m d →
  v.budget = p.budget → v.veto = p.held → v.committed.toNat = committed m d.c →
  (v.committed.toNat = users m d.committed false + v.budget.toNat +
    v.veto.toNat + quote ∧ v.committed.toNat ≤ held m d.committed false) ∧
  held m d.c true = users m d.committed true + stock

end Percolator.Conditional.Audit.Backing
