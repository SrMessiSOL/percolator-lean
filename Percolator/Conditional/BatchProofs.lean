import Percolator.Conditional.Impl.Batches
import Percolator.Reward.Proofs.ScalarFacts

/-!
# Accounting at the book and pair boundaries

Sealing prices the residual lots at the peer clearing tick. The seller
cap includes those lots. Combining converts each branch's burn from lots
to token atoms exactly once and tracks the two budgets separately.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Percolator.Conditional.BatchProofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

private theorem product_ok {a b c : UInt64} (h : (Scalar.mulDiv a b 1).eval = .ok c) :
    c.toNat = a.toNat * b.toNat := by
  rw [mulDiv_ok h, show (1 : UInt64).toNat = 1 by rfl, Nat.div_one]

private theorem residual_ok {a b c : UInt64} (h : (Scalar.sub a b).eval = .ok c) :
    b.toNat + c.toNat = a.toNat := by
  change (if b ≤ a then Except.ok (a - b) else .error Err.arithmeticOverflow) = .ok c at h
  split at h
  · next le =>
    cases h
    rw [Nat.add_comm, UInt64.toNat_sub_of_le _ _ le, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp le)]
  · cases h

private theorem min_bounds {a b c : UInt64} (h : (Scalar.min a b).eval = .ok c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat := by
  change Except.ok (if a ≤ b then a else b) = Except.ok c at h
  cases h
  split
  · next le => exact ⟨Nat.le_refl _, UInt64.le_iff_toNat_le.mp le⟩
  · next gt =>
    exact ⟨Nat.le_of_lt (Nat.lt_of_not_le fun le => gt (UInt64.le_iff_toNat_le.mpr le)),
      Nat.le_refl _⟩

private theorem gated (valid : Bool) (lots : UInt64) :
    (Depth.pick valid lots 0).toNat ≤ lots.toNat := by
  cases valid
  · exact Nat.zero_le _
  · exact Nat.le_refl _

structure SealFacts (v : Batches.SealView) (r : Batches.Sealed) : Prop where
  spent : r.spent.toNat = r.burn.toNat * r.price.toNat
  volume : r.volume = (clear v.depth).volume
  supply : r.volume.toNat + r.burn.toNat ≤ (clear v.depth).supply.toNat
  fits : r.volume.toNat + r.burn.toNat < 2 ^ 64
  sellCap : (r.volume + r.burn).toNat = r.volume.toNat + r.burn.toNat
  tick : r.tick = (clear v.depth).tick
  price : r.price.toNat = v.low.toNat + r.tick.toNat * v.step.toNat
  cap : r.spent.toNat ≤ v.budget.toNat / v.batches.toNat
  noDepth : r.volume < v.minimum → r.burn = 0

/-- No assumptions on the depth table are needed for these local bounds.
    The connection between depth and the ticket list is a separate invariant. -/
theorem seal_ok {v : Batches.SealView} {slot : UInt64} {r : Batches.Sealed}
    (h : (Batches.sealPlan v slot).eval = .ok r) : SealFacts v r := by
  simp only [Batches.sealPlan, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit] at h
  obtain ⟨_, _, _, delta, hd, price, hp, _, residual, hr, available, ha,
    lots, hm, spent, hs, rfl⟩ := h
  let best := clear v.depth
  let burn := Depth.pick (best.volume >= v.minimum) lots 0
  have gate : burn.toNat ≤ lots.toNat := gated _ _
  have bounds := min_bounds hm
  have supply : best.volume.toNat + burn.toNat ≤ best.supply.toNat := by
    calc
      _ ≤ best.volume.toNat + residual.toNat :=
        Nat.add_le_add (Nat.le_refl _) (Nat.le_trans gate bounds.1)
      _ = best.supply.toNat := residual_ok hr
  have fits := Nat.lt_of_le_of_lt supply best.supply.toNat_lt
  have seller : (best.volume + burn).toNat = best.volume.toNat + burn.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  refine ⟨product_ok hs, rfl, supply, fits, seller, rfl, ?_, ?_, ?_⟩
  · exact (add_ok hp).1.trans (congrArg (fun x => v.low.toNat + x) (product_ok hd))
  · have allowed : available.toNat ≤ v.budget.toNat / v.batches.toNat / price.toNat := by
      rw [DslArith.satSub_exact ha, UInt64.toNat_div, UInt64.toNat_div]
      exact Nat.sub_le _ _
    have limit := Nat.le_trans (Nat.le_trans gate bounds.2) allowed
    change spent.toNat ≤ _
    rw [product_ok hs]
    exact Nat.le_trans (Nat.mul_le_mul_right price.toNat limit) (Nat.div_mul_le_self _ _)
  · intro short
    have low : ¬ v.minimum ≤ best.volume :=
      fun le => Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp short) (UInt64.le_iff_toNat_le.mp le)
    have no : decide (best.volume >= v.minimum) = false := decide_eq_false_iff_not.mpr low
    exact congrArg (fun b => Depth.pick b lots 0) no

structure CombineFacts (v : Batches.CombineView) (r : Batches.Totals) : Prop where
  passSpent : r.passSpent.toNat = v.prev.passSpent.toNat + v.passBook.spent.toNat
  failSpent : r.failSpent.toNat = v.prev.failSpent.toNat + v.failBook.spent.toNat
  passBurn : r.passBurn.toNat = v.prev.passBurn.toNat + v.passBook.burn.toNat * v.lot.toNat
  failBurn : r.failBurn.toNat = v.prev.failBurn.toNat + v.failBook.burn.toNat * v.lot.toNat
  passCap : r.passSpent.toNat ≤ v.budget.toNat
  failCap : r.failSpent.toNat ≤ v.budget.toNat
  nextBatch : r.combined.toNat = v.prev.combined.toNat + 1
  passSum : r.passSum = accumulate v.prev.passSum v.passBook.price v.interval
  failSum : r.failSum = accumulate v.prev.failSum v.failBook.price v.interval
  gap : r.gap = Depth.pick (v.passBook.volume < v.minimum || v.failBook.volume < v.minimum) 1 v.prev.gap

theorem combine_ok {v : Batches.CombineView} {slot : UInt64} {r : Batches.Totals}
    (h : (Batches.combinePlan v slot).eval = .ok r) : CombineFacts v r := by
  simp only [Batches.combinePlan, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit] at h
  obtain ⟨n, hn, _, _, _, _, _, paidPass, hp, paidFail, hf, caps,
    passAtoms, hpa, failAtoms, hfa, passBurn, hpb, failBurn, hfb, rfl⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at caps
  exact ⟨(add_ok hp).1, (add_ok hf).1,
    (add_ok hpb).1.trans (congrArg (fun x => v.prev.passBurn.toNat + x) (product_ok hpa)),
    (add_ok hfb).1.trans (congrArg (fun x => v.prev.failBurn.toNat + x) (product_ok hfa)),
    UInt64.le_iff_toNat_le.mp caps.1, UInt64.le_iff_toNat_le.mp caps.2,
    (add_ok hn).1, rfl, rfl, rfl⟩

end Percolator.Conditional.BatchProofs
