import Std

/-!
# A conditional auction's funded settlement

Input amounts are integer atoms on already matched fills, after any rounding.
An independent pricing rule supplies the fills. An independent decision rule
selects one outcome or releases the collateral. Neither is established here.

The three sources of funds are separate. Each trader escrow is an aggregate
bound. Individual ownership, authorizations, transfers and payout collection
need their own checks in any on-chain implementation.
-/
set_option autoImplicit false

namespace ConditionalReward.Budget

inductive Buyer where
  | trader
  | reward
  deriving DecidableEq

structure Fill where
  buyer : Buyer
  coin : Nat
  quote : Nat

def sumAtoms (measure : Fill → Nat) : List Fill → Nat
  | [] => 0
  | x :: xs => measure x + sumAtoms measure xs

def paidBy (who : Buyer) (measure : Fill → Nat) (xs : List Fill) : Nat :=
  sumAtoms (fun x => if x.buyer = who then measure x else 0) xs

theorem partition (measure : Fill → Nat) (xs : List Fill) :
    sumAtoms measure xs = paidBy .trader measure xs + paidBy .reward measure xs := by
  unfold paidBy
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨who, n, q⟩ := f
    cases who <;> simp only [sumAtoms, ih] <;> simp <;> omega

theorem paidBy_append (who : Buyer) (measure : Fill → Nat) (xs ys : List Fill) :
    paidBy who measure (xs ++ ys) = paidBy who measure xs + paidBy who measure ys := by
  unfold paidBy
  induction xs with
  | nil => simp [sumAtoms]
  | cons x xs ih => simp only [List.cons_append, sumAtoms, ih, Nat.add_assoc]

inductive Outcome where
  | pass
  | fail
  | release

structure Round where
  pass : List Fill
  fail : List Fill

def plan (side : Outcome) (rs : List Round) : List Fill :=
  match side with
  | .pass => rs.flatMap Round.pass
  | .fail => rs.flatMap Round.fail
  | .release => []

structure Funds where
  rewardQuote : Nat
  pending : Nat
  veto : Nat
  cap : Nat
  traderQuote : Nat
  traderCoin : Nat

def Fits (f : Funds) (xs : List Fill) : Prop :=
  paidBy .reward Fill.quote xs ≤ f.cap ∧
  paidBy .trader Fill.quote xs ≤ f.traderQuote ∧ sumAtoms Fill.coin xs ≤ f.traderCoin

instance (f : Funds) (xs : List Fill) : Decidable (Fits f xs) := by
  unfold Fits
  infer_instance

/-- The decision cap is charged once across time and separately in each
    mutually exclusive scenario. All earlier obligations remain covered. -/
def Backed (f : Funds) (rs : List Round) : Prop :=
  f.pending + f.veto + f.cap ≤ f.rewardQuote ∧
  Fits f (plan .pass rs) ∧ Fits f (plan .fail rs)

instance (f : Funds) (rs : List Round) : Decidable (Backed f rs) := by
  unfold Backed
  infer_instance

theorem Backed.chosen {f : Funds} {rs : List Round} (ok : Backed f rs) (side : Outcome) :
    Fits f (plan side rs) := by
  cases side with
  | pass => exact ok.2.1
  | fail => exact ok.2.2
  | release => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem cumulative {f : Funds} {xs ys : List Round}
    (ok : Backed f (xs ++ ys)) (side : Outcome) :
    paidBy .reward Fill.quote (plan side xs) +
    paidBy .reward Fill.quote (plan side ys) ≤ f.cap := by
  have eq : plan side (xs ++ ys) = plan side xs ++ plan side ys := by
    cases side <;> simp [plan, List.flatMap_append]
  rw [← paidBy_append, ← eq]
  exact (ok.chosen side).1

/-- Balances and new obligations immediately after closing one decision. -/
structure Receipt where
  pending : Nat
  veto : Nat
  free : Nat
  spent : Nat
  traderPaid : Nat
  sellersOwed : Nat
  refundQuote : Nat
  refundCoin : Nat
  delivered : Nat
  burned : Nat

def account (f : Funds) (xs : List Fill) : Receipt :=
  let spend := paidBy .reward Fill.quote xs
  let paid := paidBy .trader Fill.quote xs
  { pending := f.pending, veto := f.veto
    free := f.rewardQuote - (f.pending + f.veto + spend)
    spent := spend, traderPaid := paid, sellersOwed := sumAtoms Fill.quote xs
    refundQuote := f.traderQuote - paid, refundCoin := f.traderCoin - sumAtoms Fill.coin xs
    delivered := paidBy .trader Fill.coin xs, burned := paidBy .reward Fill.coin xs }

structure Conserved (f : Funds) (xs : List Fill) (r : Receipt) : Prop where
  oldClaims : r.pending = f.pending
  vetoIntact : r.veto = f.veto
  bounded : r.spent ≤ f.cap
  reward : f.rewardQuote = r.pending + r.veto + r.spent + r.free
  receipts : r.sellersOwed = r.traderPaid + r.spent
  quote : f.rewardQuote + f.traderQuote =
    r.pending + r.veto + r.free + r.sellersOwed + r.refundQuote
  coin : f.traderCoin = r.refundCoin + r.delivered + r.burned
  onlyRewardBurns : r.burned = paidBy .reward Fill.coin xs
  tradersReceive : r.delivered = paidBy .trader Fill.coin xs

theorem conservation {f : Funds} {rs : List Round} (ok : Backed f rs) (side : Outcome) :
    Conserved f (plan side rs) (account f (plan side rs)) := by
  obtain ⟨limit, privateCash, stock⟩ := ok.chosen side
  have enough := ok.1
  have cash := partition Fill.quote (plan side rs)
  have token := partition Fill.coin (plan side rs)
  refine ⟨rfl, rfl, limit, ?_, cash, ?_, ?_, rfl, rfl⟩ <;> dsimp only [account] <;> omega

structure Window where
  first : Nat
  deadline : Nat
  funds : Funds

inductive State where
  | live (rounds : List Round)
  | closed (receipt : Receipt)

def record (w : Window) (slot : Nat) (next : Round) : State → Option State
  | .closed _ => none
  | .live rs =>
    if w.first ≤ slot ∧ slot < w.deadline ∧ Backed w.funds (rs ++ [next]) then
      some (.live (rs ++ [next]))
    else none

def close (w : Window) (slot : Nat) (side : Outcome) : State → Option State
  | .closed _ => none
  | .live rs =>
    if w.deadline ≤ slot ∧ Backed w.funds rs then
      some (.closed (account w.funds (plan side rs)))
    else none

theorem record_safe {w : Window} {slot : Nat} {next : Round} {before after : List Round}
    (success : record w slot next (.live before) = some (.live after)) :
    w.first ≤ slot ∧ slot < w.deadline ∧ after = before ++ [next] ∧ Backed w.funds after := by
  by_cases h : w.first ≤ slot ∧ slot < w.deadline ∧ Backed w.funds (before ++ [next])
  · rw [record, ite_eq_left h] at success
    cases success
    exact ⟨h.1, h.2.1, rfl, h.2.2⟩
  · rw [record, ite_eq_right h] at success
    cases success

theorem close_safe {w : Window} {slot : Nat} {side : Outcome} {rs : List Round} {r : Receipt}
    (success : close w slot side (.live rs) = some (.closed r)) :
    w.deadline ≤ slot ∧ Conserved w.funds (plan side rs) r := by
  by_cases h : w.deadline ≤ slot ∧ Backed w.funds rs
  · rw [close, ite_eq_left h] at success
    cases success
    exact ⟨h.1, conservation h.2 side⟩
  · rw [close, ite_eq_right h] at success
    cases success

theorem closed_once {w : Window} {slot : Nat} {side : Outcome} {s out : State}
    (success : close w slot side s = some out)
    (later : Nat) (other : Outcome) (next : Round) :
    close w later other out = none ∧ record w later next out = none := by
  cases s with
  | closed _ => cases success
  | live rs =>
    by_cases h : w.deadline ≤ slot ∧ Backed w.funds rs
    · rw [close, ite_eq_left h] at success
      cases success
      exact ⟨rfl, rfl⟩
    · rw [close, ite_eq_right h] at success
      cases success

theorem release_available (w : Window) (rs : List Round) (slot : Nat)
    (ready : w.deadline ≤ slot) (ok : Backed w.funds rs) :
    close w slot .release (.live rs) = some (.closed (account w.funds [])) := by
  simp [close, ready, ok, plan]

theorem empty_returns (f : Funds) :
    let r := account f []
    r.spent = 0 ∧ r.burned = 0 ∧ r.sellersOwed = 0 ∧
    r.refundCoin = f.traderCoin ∧ r.refundQuote = f.traderQuote := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms cumulative
#print axioms close_safe
#print axioms closed_once
#print axioms release_available

end ConditionalReward.Budget
