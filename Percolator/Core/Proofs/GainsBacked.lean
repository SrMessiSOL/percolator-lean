import Percolator.Core.Proofs.PortfolioAmounts

/-!
# The money behind unpaid gains (percolator-lean#478), for one step of the market's money

`still` is what a set of traders is still owed together. It is at most what the market owes. The money behind it is
`min (fundsOf t p) still`. It does not fall when losses come in, when a gain is booked or when somebody outside the set
is paid. When a trader of the set is paid, it falls by at most what that trader gets.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.GainsBacked
open LeanSVM.Verify.Query Percolator Percolator.Core.Impl.Settle Percolator.Core.Proofs.Portfolio

/-- Money that comes in does not lower what the market can pay. -/
theorem in_keeps {t : Terms} {p p' : Pool} {paidIn : Nat} (h : Flows p p' paidIn 0) : fundsOf t p ≤ fundsOf t p' := by
  obtain ⟨cash, insurance, lent⟩ := h
  have all : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat := by omega
  unfold fundsOf
  rw [all]
  generalize min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = limit
  omega

/-- What the market can pay falls by at most what goes out, lent insurance included. -/
theorem out_takes {t : Terms} {p p' : Pool} {paid : Nat} (h : Flows p p' 0 paid) :
    fundsOf t p ≤ fundsOf t p' + paid := by
  obtain ⟨cash, insurance, lent⟩ := h
  have all : p'.insurance.toNat + p'.lent.toNat = p.insurance.toNat + p.lent.toNat := by omega
  unfold fundsOf
  rw [all]
  generalize min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 = limit
  omega

/-- **Somebody else is paid**, in full or in part. -/
theorem other_paid {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} {still : Nat}
    (h : (payGains inPart t p x).eval = .ok (p', x')) (owed : still + x.unpaid.toNat ≤ p.owed.toNat) :
    min (fundsOf t p) still ≤ fundsOf t p' ∧ still + x'.unpaid.toNat ≤ p'.owed.toNat := by
  obtain ⟨-, -, unpaid, flows, left⟩ := payGains_exact h
  have takes := out_takes (t := t) flows
  have cash := flows.cash
  have pool : p'.cash.toNat ≤ fundsOf t p' := by
    unfold fundsOf
    omega
  split at unpaid <;> rename_i full
  · rw [ite_eq_left full] at takes left cash
    omega
  · rw [ite_eq_right full] at takes left cash
    split at unpaid <;> rename_i part
    · rw [ite_eq_left part] at takes left cash
      have : p.cash.toNat ≤ fundsOf t p := by
        unfold fundsOf
        omega
      have : ¬ p.owed.toNat ≤ fundsOf t p := fun c => full ⟨part.1, c⟩
      omega
    · rw [ite_eq_right part] at takes left cash
      omega

/-- **A trader of the set is paid.** What is still owed to the set and the money behind it fall by at most what the
trader gets. -/
theorem own_paid {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} {still : Nat}
    (h : (payGains inPart t p x).eval = .ok (p', x')) (mine : x.unpaid.toNat ≤ still) (owed : still ≤ p.owed.toNat) :
    min (fundsOf t p) still ≤ fundsOf t p' + (x'.cash.toNat - x.cash.toNat) ∧
    still - (x'.cash.toNat - x.cash.toNat) ≤ p'.owed.toNat ∧ x'.cash.toNat - x.cash.toNat ≤ x.unpaid.toNat := by
  obtain ⟨-, cash, unpaid, flows, left⟩ := payGains_exact h
  have takes := out_takes (t := t) flows
  split at cash <;> rename_i full
  · rw [ite_eq_left full] at takes left
    omega
  · rw [ite_eq_right full] at takes left
    split at cash <;> rename_i part
    · rw [ite_eq_left part] at takes left
      have : p.cash.toNat ≤ fundsOf t p := by
        unfold fundsOf
        omega
      have : ¬ p.owed.toNat ≤ fundsOf t p := fun c => full ⟨part.1, c⟩
      omega
    · rw [ite_eq_right part] at takes left
      omega

/-- **Somebody else's position is settled**: a loss comes in, or a gain is booked. -/
theorem other_settled {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64} {still : Nat}
    (h : (settle k p x).eval = .ok (p', x', debt)) (owed : still + x.unpaid.toNat ≤ p.owed.toNat) :
    fundsOf t p ≤ fundsOf t p' ∧ still + x'.unpaid.toNat ≤ p'.owed.toNat := by
  obtain ⟨unpaid, -, -, flows, left, -⟩ := settle_exact h
  exact ⟨in_keeps flows, by omega⟩

/-- Losses, debts and the buffer's money come in. -/
theorem collected {t : Terms} {p p' : Pool} {money : UInt64} {still : Nat}
    (h : (collect p money).eval = .ok p') (owed : still ≤ p.owed.toNat) :
    fundsOf t p ≤ fundsOf t p' ∧ still ≤ p'.owed.toNat := by
  obtain ⟨flows, same⟩ := collect_flows h
  exact ⟨in_keeps flows, same ▸ owed⟩

end Percolator.Core.Proofs.GainsBacked
