import Percolator.Conditional.LockProofs
import Percolator.Conditional.BatchProofs
import Percolator.Conditional.ClearingProofs

/-!
# The sealed price and the fee hold

The submission and posting views here describe the same ticket. The
book may gain depth between submission and sealing. Only its final
depth is shared by the seal and the posting. The link records field
identities, leaving account authentication to the transaction proofs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.SealedFee
open LeanSVM.Verify.Query
open Percolator.Reward.Proofs.Scalar (mulDiv_ok)

/-- The immutable grid, ticket fields and the sealed book used in posting.
    Neither the outcome nor a fill is an input to the fee base. -/
structure Linked (o : Orders.Submission) (r : Orders.Reservation)
    (b : Batches.SealView) (s : Batches.Sealed) (t : Orders.Sealed) : Prop where
  low : b.low = o.low
  step : b.step = o.step
  deadline : b.deadline = o.endSlot
  world : t.world = o.world
  lot : t.lot = o.lot
  rate : t.rate = o.rate
  buy : t.buy = o.buy
  tick : t.tick = o.tick
  lots : t.lots = o.lots
  prior : t.prior = r.prior
  depth : t.depth = b.depth
  price : t.price = s.price
  level : t.level = s.tick
  volume : t.volume = s.volume
  burn : t.burn = s.burn

variable {o : Orders.Submission} {r : Orders.Reservation}
  {b : Batches.SealView} {s : Batches.Sealed} {t : Orders.Sealed}
  {submitSlot sealSlot postSlot : UInt64}

private theorem eligible_limit {buy : Bool} {tick level : UInt64}
    (inside : level.toNat ≤ 7) (accepted : Orders.eligible buy tick level = true) :
    level.toNat ≤ (Depth.pick buy tick 7).toNat := by
  cases buy
  · exact inside
  · change decide (level ≤ tick) = true at accepted
    exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true accepted)

/-- A bid accepts only prices at or below its limit. An ask can receive a
    higher price than its limit, but never above the last grid price. -/
theorem price_bound (same : Linked o r b s t)
    (sealedOk : (Batches.sealPlan b sealSlot).eval = .ok s)
    (accepted : Orders.eligible (t.buy == 1) t.tick t.level = true) :
    t.price.toNat ≤ o.low.toNat + o.step.toNat * (Depth.pick (o.buy == 1) o.tick 7).toNat := by
  have facts := BatchProofs.seal_ok sealedOk
  have inside : s.tick.toNat ≤ 7 := by
    rw [facts.tick]
    exact (ClearingProofs.clear_words b.depth).inside
  rw [same.buy, same.tick, same.level] at accepted
  rw [same.price, facts.price, same.low, same.step, Nat.mul_comm s.tick.toNat o.step.toNat]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (eligible_limit inside accepted))

/-- Covers the full eligible size, even when the book loses or the order
    receives no fill. An ineligible order contributes zero. -/
theorem notional_bound (same : Linked o r b s t)
    (sealedOk : (Batches.sealPlan b sealSlot).eval = .ok s) :
    (acceptedLots t).toNat * t.price.toNat ≤ LockProofs.quoteBound o := by
  by_cases accepted : Orders.eligible (t.buy == 1) t.tick t.level = true
  · have size : acceptedLots t = o.lots := by
      rw [acceptedLots, accepted]
      exact same.lots
    rw [size, LockProofs.quoteBound]
    exact Nat.mul_le_mul_left _ (price_bound same sealedOk accepted)
  · have zero : acceptedLots t = 0 := by simp [acceptedLots, Depth.pick, accepted]
    rw [zero, show (0 : UInt64).toNat = 0 by rfl, Nat.zero_mul]
    exact Nat.zero_le _

/-- The prospective fee is bounded even before any receipt is posted. -/
theorem within_hold (same : Linked o r b s t)
    (sealedOk : (Batches.sealPlan b sealSlot).eval = .ok s) :
    ((acceptedLots t).toNat * t.price.toNat * t.rate.toNat + 999999) / 1000000 ≤
      LockProofs.feeHold o := by
  rw [same.rate, LockProofs.feeHold]
  exact Nat.div_le_div_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ (notional_bound same sealedOk)) (Nat.le_refl _))

/-- Extract the checked notional and fee from the successful posting. -/
private theorem actual_charge {p : Orders.Posted}
    (posted : (Orders.settle t postSlot).eval = .ok p) :
    ∃ amount : UInt64, amount.toNat = (acceptedLots t).toNat * t.price.toNat ∧
      (Orders.charge amount t.rate).eval = .ok p.fee := by
  simp only [Orders.settle, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at posted
  obtain ⟨amount, hn, fee, charged, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := posted
  refine ⟨amount, ?_, charged⟩
  simpa only [acceptedLots, UInt64.reduceToNat, Nat.div_one] using mulDiv_ok hn

/-- The checked debit fits the additional hold for this ticket, regardless
    of how much principal the two mutually exclusive outcomes share. -/
theorem posted_covered {p : Orders.Posted} (same : Linked o r b s t)
    (reserved : (Orders.reserve o submitSlot).eval = .ok r)
    (sealedOk : (Batches.sealPlan b sealSlot).eval = .ok s)
    (posted : (Orders.settle t postSlot).eval = .ok p) :
    o.locks.fees.toNat + p.fee.toNat ≤ r.fees.toNat := by
  obtain ⟨amount, eq, charged⟩ := actual_charge posted
  rw [same.rate] at charged
  refine LockProofs.fee_covered (LockProofs.reserve_ok reserved) ?_ charged
  rw [eq]
  exact notional_bound same sealedOk

theorem ineligible_zero {p : Orders.Posted}
    (posted : (Orders.settle t postSlot).eval = .ok p)
    (off : Orders.eligible (t.buy == 1) t.tick t.level = false) :
    p.fee = 0 := by
  have zero : acceptedLots t = 0 := by simp [acceptedLots, Depth.pick, off]
  have equation := (posting posted).fee
  rw [zero, show (0 : UInt64).toNat = 0 by rfl, Nat.zero_mul, Nat.zero_mul] at equation
  exact UInt64.toNat_inj.mp (equation.trans (by decide))

#print axioms notional_bound
#print axioms within_hold
#print axioms posted_covered
#print axioms ineligible_zero

end Percolator.Conditional.Proofs.SealedFee
