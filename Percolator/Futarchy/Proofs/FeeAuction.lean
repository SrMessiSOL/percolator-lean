import Percolator.Futarchy.Audit.FeeAuction

set_option autoImplicit false

namespace Percolator.Futarchy.Seed.Proofs
open Percolator.Futarchy.Seed.Audit

private theorem paymentBound (goal : Nat) (s : Book) (r : Round) :
    paid goal s r ≤ pot goal s r := by
  unfold paid
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm (r.bids + r.virtual)]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem fundingRound : FundingRound := by
  intro goal s r h
  have allowed := paymentBound goal s r
  have limit : pot goal s r ≤ (s.rollover + r.fees) / 2 := by
    rw [pot, ite_eq_left h]
    exact Nat.min_le_right _ _
  simp [settle, h, allowed]
  omega

theorem burningRound : BurningRound := by
  intro goal s r h
  have off := Nat.not_lt.mpr h
  have full : pot goal s r = min r.cap (s.rollover + r.fees) := by rw [pot, ite_eq_right off]
  have allowed := paymentBound goal s r
  have limit : pot goal s r ≤ s.rollover + r.fees := full ▸ Nat.min_le_right _ _
  simp [settle, off, full, Nat.sub_add_cancel (Nat.le_trans allowed limit)]

theorem emptyRound : EmptyRound := by
  intro goal s r h
  simp [settle, paid, h]

private theorem splitFloor (n d : Nat) (xs : List Nat) :
    (xs.map (fun x => n * x / d)).sum ≤ n * xs.sum / d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    by_cases hd : d = 0
    · simp only [hd, Nat.div_zero, Nat.zero_add] at ih ⊢
      exact ih
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _)
      ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp ih)

theorem claimsCovered : ClaimsCovered := by
  intro goal s r xs h
  have bound := splitFloor (pot goal s r) (r.bids + r.virtual) xs
  rw [h] at bound
  exact bound

theorem balancedHistory : BalancedHistory := by
  intro goal s t fees claimed bids hist
  induction hist with
  | empty => simp
  | @claim f q b prev amount _ enough ih =>
    rcases ih with ⟨quote, coins, mono, final⟩
    exact ⟨by dsimp; omega, coins, mono, final⟩
  | @auction f q b prev r _ ih =>
    rcases ih with ⟨quote, coins, mono, final⟩
    by_cases h : prev.matched < goal
    · obtain ⟨_, _, roll, pend, amt, coin, burn⟩ := fundingRound goal prev r h
      exact ⟨by omega, by omega, by omega, by omega⟩
    · obtain ⟨_, roll, pend, amt, coin, burn⟩ := burningRound goal prev r (Nat.le_of_not_lt h)
      refine ⟨by omega, by omega, by omega, fun done => ?_⟩
      obtain ⟨same, fixed, destroyed⟩ := final done
      exact ⟨amt.trans same, coin.trans fixed, by omega⟩

theorem fundingCapacity : FundingCapacity := by
  intro goal s t fees claimed bids hist
  induction hist with
  | empty => simp
  | claim _ _ _ ih => exact ih
  | @auction f q b prev r _ ih =>
    by_cases h : prev.matched < goal
    · obtain ⟨_, _, roll, _, amt, _, _⟩ := fundingRound goal prev r h
      omega
    · obtain ⟨_, roll, _, amt, _, _⟩ := burningRound goal prev r (Nat.le_of_not_lt h)
      omega

theorem closedShortfall : ClosedShortfall := by
  intro goal s t claimed bids hist shortfall
  have bound := fundingCapacity goal s t 0 claimed bids hist
  omega

theorem abandonGuard : AbandonGuard := by
  intro goal s final idle finalFees
  unfold abandon
  split
  · rename_i h
    exact iff_of_true rfl ⟨h.1, h.2.1, by omega⟩
  · rename_i h
    refine iff_of_false (by decide) ?_
    rintro ⟨done, quiet, short⟩
    exact h ⟨done, quiet, by omega, by omega⟩

theorem abandonShortfall : AbandonShortfall := by
  intro goal s final idle finalFees enabled t fees claimed bids last hist
  obtain ⟨_, _, short⟩ := (abandonGuard goal s final idle finalFees).mp enabled
  have capacity := fundingCapacity goal s t fees claimed bids hist
  omega

theorem abandonBalances : AbandonBalances := by
  intro goal s final idle finalFees nextGoal u exit
  unfold abandon at exit
  split at exit
  · cases exit
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem abandonHistory : AbandonHistory := by
  intro goal s final idle finalFees nextGoal u t fees claimed bids exit hist
  obtain ⟨mode, matched, coin, carry, pending, burn⟩ :=
    abandonBalances goal s final idle finalFees nextGoal u exit
  subst nextGoal
  obtain ⟨quote, _, _, after⟩ := balancedHistory 0 u t fees claimed bids hist
  obtain ⟨fixed, held, burned⟩ := after (Nat.zero_le _)
  refine ⟨by omega, by omega, fixed.trans matched, held.trans coin, ?_, ?_⟩
  · intro done quiet remaining
    simp [abandon]
  · intro r
    obtain ⟨full, _, _, _, _, burnedAll⟩ := burningRound 0 t r (Nat.zero_le _)
    exact ⟨full, burnedAll⟩

end Percolator.Futarchy.Seed.Proofs
