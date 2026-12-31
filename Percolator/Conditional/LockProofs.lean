import Percolator.Conditional.PostingProofs

/-!
# Collateral after a successful conditional order

A trader backs the principal of either outcome and the sum of all fee
holds. The fee base is the full quantity at the bid limit or at the
highest ask clearing price. The FIFO offset is the depth at the order's
level immediately before the handler updates the book.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Percolator.Conditional.LockProofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

def quoteBound (v : Orders.Submission) : Nat :=
  v.lots.toNat * (v.low.toNat + v.step.toNat * (Depth.pick (v.buy == 1) v.tick 7).toNat)

def feeHold (v : Orders.Submission) : Nat :=
  (quoteBound v * v.rate.toNat + 999999) / 1000000

/-- The position keeps its deposits. Only the selected world's principal,
    batch and side are changed. Both outcomes share fees and pending count. -/
def updated (v : Orders.Submission) (r : Orders.Reservation) : Orders.Locks :=
  let yes := v.world == 0
  let l := v.locks
  { cash := l.cash, stock := l.stock
    yesCash := Depth.pick yes r.quote l.yesCash, noCash := Depth.pick yes l.noCash r.quote
    yesCoin := Depth.pick yes r.coins l.yesCoin, noCoin := Depth.pick yes l.noCoin r.coins
    fees := r.fees, pending := r.pending
    yesBatch := Depth.pick yes v.batch l.yesBatch, noBatch := Depth.pick yes l.noBatch v.batch
    yesSide := Depth.pick yes v.buy l.yesSide, noSide := Depth.pick yes l.noSide v.buy }

structure Covered (l : Orders.Locks) : Prop where
  yesCash : l.yesCash.toNat + l.fees.toNat ≤ l.cash.toNat
  noCash : l.noCash.toNat + l.fees.toNat ≤ l.cash.toNat
  yesCoin : l.yesCoin.toNat ≤ l.stock.toNat
  noCoin : l.noCoin.toNat ≤ l.stock.toNat

structure Reserved (v : Orders.Submission) (r : Orders.Reservation) : Prop where
  covered : Covered (updated v r)
  fees : r.fees.toNat = v.locks.fees.toNat + feeHold v
  quote : r.quote.toNat = (Depth.pick (v.world == 0) v.locks.yesCash v.locks.noCash).toNat +
    (if v.buy == 1 then quoteBound v else 0)
  coins : r.coins.toNat = (Depth.pick (v.world == 0) v.locks.yesCoin v.locks.noCoin).toNat +
    (Depth.pick (v.buy == 1) 0 v.lots).toNat * v.lot.toNat
  pending : r.pending.toNat = v.locks.pending.toNat + 1
  fifo : r.prior = bucket v.depth (v.buy == 1) v.tick
  bids : r.totalBid.toNat = v.totalBid.toNat + (Depth.pick (v.buy == 1) v.lots 0).toNat
  asks : r.totalAsk.toNat = v.totalAsk.toNat + (Depth.pick (v.buy == 1) 0 v.lots).toNat

private theorem both {yes : Bool} {a b fresh cap : UInt64}
    (h : fresh ≤ cap ∧ Depth.pick yes b a ≤ cap) :
    Depth.pick yes fresh a ≤ cap ∧ Depth.pick yes b fresh ≤ cap := by
  cases yes
  · exact ⟨h.2, h.1⟩
  · exact h

private theorem covered_cash {cash fees free locked : UInt64}
    (h : (Scalar.sub cash fees).eval = .ok free) (bound : locked ≤ free) :
    locked.toNat + fees.toNat ≤ cash.toNat := by
  change (if fees ≤ cash then Except.ok (cash - fees) else .error Err.arithmeticOverflow) = .ok free at h
  split at h
  · next le =>
    cases h
    have available := UInt64.le_iff_toNat_le.mp bound
    rw [UInt64.toNat_sub_of_le _ _ le] at available
    have funded := UInt64.le_iff_toNat_le.mp le
    omega
  · cases h

private theorem product_ok {x y z : UInt64} (h : (Scalar.mulDiv x y 1).eval = .ok z) :
    z.toNat = x.toNat * y.toNat := by
  rw [mulDiv_ok h, show (1 : UInt64).toNat = 1 by rfl, Nat.div_one]

private theorem buyer {q : UInt64} {amount : Nat} (buy : Bool) (h : q.toNat = amount) :
    (Depth.pick buy q 0).toNat = if buy then amount else 0 := by
  cases buy
  · rfl
  · exact h

/-- The checks cover both possible outcomes, including the fees on the
    opposite book, without an assumption about previous collateralization. -/
theorem reserve_ok {v : Orders.Submission} {slot : UInt64} {r : Orders.Reservation}
    (h : (Orders.reserve v slot).eval = .ok r) : Reserved v r := by
  simp only [Orders.reserve, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    exists_unit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, bids, hb, asks, ha, distance, hd, price, hp, amount, hm,
    hold, hh, fees, hf, quote, hq, size, hs, coins, hc, available, hv,
    cashCover, stockCover, pending, hn, rfl⟩ := h
  have cash := both cashCover
  have stock := both stockCover
  have cost : amount.toNat = quoteBound v := by
    unfold quoteBound
    rw [product_ok hm, (add_ok hp).1, product_ok hd]
  have holdEq : hold.toNat = feeHold v := by
    unfold feeHold
    rw [Proofs.charge_ok hh, cost]
  exact ⟨⟨covered_cash hv cash.1, covered_cash hv cash.2,
      UInt64.le_iff_toNat_le.mp stock.1, UInt64.le_iff_toNat_le.mp stock.2⟩,
    (add_ok hf).1.trans (congrArg (fun x => v.locks.fees.toNat + x) holdEq),
    (add_ok hq).1.trans (congrArg
      (fun x => (Depth.pick (v.world == 0) v.locks.yesCash v.locks.noCash).toNat + x)
      (buyer (v.buy == 1) cost)),
    (add_ok hc).1.trans (congrArg
      (fun x => (Depth.pick (v.world == 0) v.locks.yesCoin v.locks.noCoin).toNat + x)
      (product_ok hs)),
    (add_ok hn).1, rfl, (add_ok hb).1, (add_ok ha).1⟩

/-- At any chargeable notional within the order's bound, the actual
    rounded fee fits in the incremental hold, including an unfilled order. -/
theorem fee_covered {v : Orders.Submission} {r : Orders.Reservation}
    (p : Reserved v r) {amount fee : UInt64} (le : amount.toNat ≤ quoteBound v)
    (charged : (Orders.charge amount v.rate).eval = .ok fee) :
    v.locks.fees.toNat + fee.toNat ≤ r.fees.toNat := by
  rw [p.fees, Proofs.charge_ok charged]
  unfold feeHold
  exact Nat.add_le_add (Nat.le_refl _) (Nat.div_le_div_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ le) (Nat.le_refl _)))

/-- The checked locks and the stored locks use exactly the same fields. -/
theorem position_written (v : Orders.Submission) (r : Orders.Reservation) (now slot : UInt64) :
    let l := updated v r
    (Orders.placeHandler now).fields 1 v slot r = Position.set [
      .yesCash l.yesCash, .noCash l.noCash, .yesCoin l.yesCoin, .noCoin l.noCoin,
      .fees l.fees, .pending l.pending, .yesBatch l.yesBatch, .noBatch l.noBatch,
      .yesSide l.yesSide, .noSide l.noSide] := rfl

/-- Receipt posting can recover the original queue offset even after
    other orders have arrived at the same tick. -/
theorem ticket_written {v : Orders.Submission} {r : Orders.Reservation} {slot : UInt64}
    (h : (Orders.reserve v slot).eval = .ok r) (now : UInt64) :
    (Orders.placeHandler now).fields 2 v slot r =
      Ticket.init { book := v.bookKey, position := v.positionKey, buy := v.buy, tick := v.tick,
                    lots := v.lots, prior := bucket v.depth (v.buy == 1) v.tick, done := 0, payer := v.payer } :=
  congrArg (fun n => Ticket.init
    { book := v.bookKey, position := v.positionKey, buy := v.buy, tick := v.tick,
      lots := v.lots, prior := n, done := 0, payer := v.payer }) (reserve_ok h).fifo

end Percolator.Conditional.LockProofs
