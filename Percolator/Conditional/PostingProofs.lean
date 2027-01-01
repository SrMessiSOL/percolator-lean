import Percolator.Conditional.FillProofs
import Percolator.Conditional.Impl.Custody
import Percolator.Reward.Proofs.ScalarFacts

/-!
# Local accounting of signed custody plans and ticket posting

These facts concern the actual successful scalar computations, in token
atoms and lots. They do not posit a matched book or an SPL transition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

private theorem sub_balance {a b c : UInt64} (h : (Scalar.sub a b).eval = .ok c) :
    c.toNat + b.toNat = a.toNat := by
  change (if b ≤ a then Except.ok (a - b) else Except.error Err.arithmeticOverflow) = .ok c at h
  split at h
  · next le =>
    cases h
    rw [UInt64.toNat_sub_of_le _ _ le, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp le)]
  · cases h

private theorem min_balance {a b c : UInt64} (h : (Scalar.min a b).eval = .ok c) :
    c.toNat = Nat.min a.toNat b.toNat := by
  change Except.ok (if a ≤ b then a else b) = Except.ok c at h
  cases h
  split
  · next le => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
  · next gt =>
    exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun le =>
      gt (UInt64.le_iff_toNat_le.mpr le)))).symm

/-- The low-word test for an exact multiple remains valid when the
    numerator exceeds one limb. Only the checked sum must fit a limb. -/
theorem charge_ok {quote rate fee : UInt64} (h : (Orders.charge quote rate).eval = .ok fee) :
    fee.toNat = (quote.toNat * rate.toNat + 999999) / 1000000 := by
  simp only [Orders.charge, Scalar.eval_ok_bind] at h
  obtain ⟨q, floor, charged⟩ := h
  have quotient : q.toNat = quote.toNat * rate.toNat / 1000000 := mulDiv_ok floor
  have whole : (quote * rate = q * 1000000) ↔ quote.toNat * rate.toNat % 1000000 = 0 := by
    have left : (quote * rate).toNat = quote.toNat * rate.toNat % 2 ^ 64 := UInt64.toNat_mul ..
    have right : (q * 1000000).toNat = q.toNat * 1000000 % 2 ^ 64 := UInt64.toNat_mul ..
    rw [← UInt64.toNat_inj, left, right, quotient]
    generalize quote.toNat * rate.toNat = n
    omega
  rw [(add_ok charged).1, quotient]
  simp only [Orders.extra, beq_iff_eq, whole]
  split <;> simp only [UInt64.reduceToNat] <;> omega

def acceptedLots (v : Orders.Sealed) : UInt64 :=
  Depth.pick (Orders.eligible (v.buy == 1) v.tick v.level) v.lots 0

def executableLots (v : Orders.Sealed) : UInt64 :=
  Depth.pick (v.outcome == v.world + 1) (acceptedLots v) 0

def earlierLots (v : Orders.Sealed) : Nat :=
  (ahead v.depth (v.buy == 1) v.tick).toNat + v.prior.toNat

def availableLots (v : Orders.Sealed) : Nat :=
  v.volume.toNat + (Depth.pick (v.buy == 1) 0 v.burn).toNat

def spent (v : Orders.Sealed) (r : Orders.Posted) : Nat := r.fill.toNat * v.price.toNat
def quantity (v : Orders.Sealed) (r : Orders.Posted) : Nat := r.fill.toNat * v.lot.toNat

structure Posting (v : Orders.Sealed) (r : Orders.Posted) : Prop where
  pending : r.pending.toNat + 1 = v.pending.toNat
  liability : r.committed.toNat + r.fee.toNat = v.committed.toNat
  fee : r.fee.toNat = ((acceptedLots v).toNat * v.price.toNat * v.rate.toNat + 999999) / 1000000
  fill : r.fill.toNat = Nat.min (executableLots v).toNat (availableLots v - earlierLots v)
  capFits : availableLots v < 2 ^ 64
  earlierFits : earlierLots v < 2 ^ 64
  buy : v.buy = 1 →
    r.cash.toNat + spent v r + r.fee.toNat = v.cash.toNat ∧
    r.stock.toNat = v.stock.toNat + quantity v r
  sell : v.buy ≠ 1 →
    r.cash.toNat + r.fee.toNat = v.cash.toNat + spent v r ∧
    r.stock.toNat + quantity v r = v.stock.toNat

theorem posting {v : Orders.Sealed} {slot : UInt64} {r : Orders.Posted}
    (h : (Orders.settle v slot).eval = .ok r) : Posting v r := by
  simp only [Orders.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨notional, hn, fee, hf, committed, hr, pending, hp, prior, hb, cap, hc, fill, hi,
    payment, hm, coins, hq, net, he, debited, hd, cash, ha, sold, hs, stock, ht, rfl⟩ := h
  have notional_eq : notional.toNat = (acceptedLots v).toNat * v.price.toNat := by
    simpa only [acceptedLots, UInt64.reduceToNat, Nat.div_one] using mulDiv_ok hn
  have payment_eq : payment.toNat = fill.toNat * v.price.toNat := by
    rw [mulDiv_ok hm, show (1 : UInt64).toNat = 1 by rfl, Nat.div_one]
  have coins_eq : coins.toNat = fill.toNat * v.lot.toNat := by
    rw [mulDiv_ok hq, show (1 : UInt64).toNat = 1 by rfl, Nat.div_one]
  have net_eq := sub_balance he
  have debited_eq := sub_balance hd
  have cash_eq := (add_ok ha).1
  have sold_eq := sub_balance hs
  have stock_eq := (add_ok ht).1
  refine ⟨sub_balance hp, sub_balance hr, ?_, ?_, (add_ok hc).2, (add_ok hb).2, ?_, ?_⟩
  · exact (charge_ok hf).trans (by rw [notional_eq])
  · simpa only [Fills.remaining_exact, (add_ok hc).1, (add_ok hb).1, availableLots,
      earlierLots, executableLots, acceptedLots] using min_balance hi
  · intro buy
    simp only [Depth.pick, buy, beq_self_eq_true, ↓reduceIte, UInt64.reduceToNat,
      Nat.add_zero] at debited_eq cash_eq sold_eq stock_eq
    dsimp only [spent, quantity]
    rw [cash_eq, ← payment_eq, debited_eq, net_eq, stock_eq, sold_eq, coins_eq]
    exact ⟨rfl, rfl⟩
  · intro sell
    simp only [Depth.pick, beq_iff_eq, sell, ↓reduceIte, UInt64.reduceToNat,
      Nat.add_zero] at debited_eq cash_eq sold_eq stock_eq
    dsimp only [spent, quantity]
    rw [cash_eq, debited_eq, ← payment_eq, stock_eq, ← coins_eq, sold_eq]
    exact ⟨by rw [Nat.add_right_comm, net_eq], rfl⟩

/-- The cap and the priority offset both fit, so the actual checked
    computations agree with the FIFO fill used by the aggregate proof. -/
theorem Posting.fill_eq {v : Orders.Sealed} {r : Orders.Posted} (p : Posting v r) :
    r.fill.toNat = Fills.fill v.depth (v.buy == 1) v.level (v.outcome == v.world + 1)
      (v.volume + Depth.pick (v.buy == 1) 0 v.burn) ⟨v.tick, v.lots, v.prior⟩ := by
  have cap := p.capFits
  have prior := p.earlierFits
  unfold availableLots at cap
  unfold earlierLots at prior
  simp only [Fills.fill, Fills.remaining_exact, UInt64.toNat_add,
    Nat.mod_eq_of_lt cap, Nat.mod_eq_of_lt prior]
  exact p.fill

structure Deposit (v : Custody.Move.View) (slot : UInt64) (r : Custody.Move.Plan) : Prop where
  live : v.outcome = 0
  timely : slot < v.deadline
  positive : 0 < v.requested
  amount : r.amount = v.requested
  balance : r.balance.toNat = v.balance.toNat + r.amount.toNat

structure Withdrawal (v : Custody.Move.View) (r : Custody.Move.Plan) : Prop where
  ready : v.outcome = 3 ∨ ((v.outcome = 1 ∨ v.outcome = 2) ∧ v.pending = 0)
  positive : 0 < v.balance
  amount : r.amount = v.balance
  balance : r.balance = 0

theorem deposit {v : Custody.Move.View} {slot : UInt64} {r : Custody.Move.Plan}
    (h : (Custody.Move.transferPlan false v slot).eval = .ok r) : Deposit v slot r := by
  unfold Custody.Move.transferPlan at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, exists_const,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨live, timely⟩, positive, total, grown, claims, _, rfl⟩ := h
  exact ⟨live, timely, positive, rfl, (add_ok grown).1⟩

theorem withdrawal {v : Custody.Move.View} {slot : UInt64} {r : Custody.Move.Plan}
    (h : (Custody.Move.transferPlan true v slot).eval = .ok r) : Withdrawal v r := by
  unfold Custody.Move.transferPlan at h
  simp only [↓reduceIte] at h
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, exists_const,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨ready, positive, claims, _, rfl⟩ := h
  exact ⟨ready, positive, rfl, rfl⟩

#print axioms posting
#print axioms Posting.fill_eq
#print axioms deposit
#print axioms withdrawal

end Percolator.Conditional.Proofs
