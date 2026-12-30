import Percolator.Core.Proofs.PortfolioAmounts

/-!
# The money behind unpaid gains (percolator-lean#478), for one step of the market's money

`V` is what a set of traders is still owed together. It is at most what the market owes. The money behind it is
`min (fundsOf t p) V`. `Keeps` says: a step lowers it by at most `gone`, which is what the step paid to the set and
what a loss took from the set's unpaid gains. Such steps chain (`Keeps.trans`), so it holds for any number of them.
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

/-- From `p`, where the set is still owed `V`, to `p'`, where it is still owed `V'`. -/
def Keeps (t : Terms) (p : Pool) (V : Nat) (p' : Pool) (V' gone : Nat) : Prop :=
  min (fundsOf t p) V ≤ min (fundsOf t p') V' + gone ∧ V' ≤ p'.owed.toNat

/-- Steps chain: what they took adds up. -/
theorem Keeps.trans {t : Terms} {p p1 p2 : Pool} {V V1 V2 a b : Nat} (h : Keeps t p V p1 V1 a)
    (h' : Keeps t p1 V1 p2 V2 b) : Keeps t p V p2 V2 (a + b) := by
  unfold Keeps at *
  omega

/-- **Losses, debts and the buffer's money come in.** -/
theorem collected {t : Terms} {p p' : Pool} {money : UInt64} {V : Nat} (h : (collect p money).eval = .ok p')
    (owed : V ≤ p.owed.toNat) : Keeps t p V p' V 0 := by
  obtain ⟨flows, same⟩ := collect_flows h
  have := in_keeps (t := t) flows
  have := same ▸ owed
  unfold Keeps
  omega

/-- **The insurance changes** (a deposit, or Op 9): the market can still pay what it owes, or as much as before. -/
theorem insurance_changed {t : Terms} {p p' : Pool} {V : Nat} (same : p'.owed = p.owed)
    (stays : min p.owed.toNat (fundsOf t p) ≤ fundsOf t p') (owed : V ≤ p.owed.toNat) : Keeps t p V p' V 0 := by
  have := same ▸ owed
  unfold Keeps
  omega

/-- **Somebody outside the set is settled**: a loss comes in, or a gain is booked. -/
theorem other_settled {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64} {V : Nat}
    (h : (settle k p x).eval = .ok (p', x', debt)) (owed : V + x.unpaid.toNat ≤ p.owed.toNat) :
    Keeps t p V p' V 0 ∧ V + x'.unpaid.toNat ≤ p'.owed.toNat := by
  obtain ⟨unpaid, -, -, flows, left, -⟩ := settle_exact h
  have := in_keeps (t := t) flows
  unfold Keeps
  omega

/-- **A trader of the set is settled.** A gain only adds to what is owed. A loss may take from the unpaid gain: that
is what is lost. `rest` is what the others of the set are still owed. -/
theorem own_settled {t : Terms} {k : UInt64} {p p' : Pool} {x x' : Trader} {debt : UInt64} {rest : Nat}
    (h : (settle k p x).eval = .ok (p', x', debt)) (owed : rest + x.unpaid.toNat ≤ p.owed.toNat) :
    Keeps t p (rest + x.unpaid.toNat) p' (rest + x'.unpaid.toNat) (x.unpaid.toNat - x'.unpaid.toNat) := by
  obtain ⟨unpaid, -, -, flows, left, -⟩ := settle_exact h
  have := in_keeps (t := t) flows
  unfold Keeps
  omega

/-- **Somebody outside the set is paid**, in full or in part. -/
theorem other_paid {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} {V : Nat}
    (h : (payGains inPart t p x).eval = .ok (p', x')) (owed : V + x.unpaid.toNat ≤ p.owed.toNat) :
    Keeps t p V p' V 0 ∧ V + x'.unpaid.toNat ≤ p'.owed.toNat := by
  obtain ⟨-, -, unpaid, flows, left⟩ := payGains_exact h
  have takes := out_takes (t := t) flows
  have cash := flows.cash
  have pool : p'.cash.toNat ≤ fundsOf t p' := by
    unfold fundsOf
    omega
  unfold Keeps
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

/-- **A trader of the set is paid**: the money behind falls by at most what the trader gets. -/
theorem own_paid {inPart : Bool} {t : Terms} {p p' : Pool} {x x' : Trader} {rest : Nat}
    (h : (payGains inPart t p x).eval = .ok (p', x')) (owed : rest + x.unpaid.toNat ≤ p.owed.toNat) :
    Keeps t p (rest + x.unpaid.toNat) p' (rest + x'.unpaid.toNat) (x'.cash.toNat - x.cash.toNat) ∧
    x.unpaid.toNat = x'.unpaid.toNat + (x'.cash.toNat - x.cash.toNat) := by
  obtain ⟨-, cash, unpaid, flows, left⟩ := payGains_exact h
  have takes := out_takes (t := t) flows
  unfold Keeps
  split at cash <;> rename_i full
  · rw [ite_eq_left full] at takes left unpaid
    omega
  · rw [ite_eq_right full] at takes left unpaid
    split at cash <;> rename_i part
    · rw [ite_eq_left part] at takes left unpaid
      have : p.cash.toNat ≤ fundsOf t p := by
        unfold fundsOf
        omega
      have : ¬ p.owed.toNat ≤ fundsOf t p := fun c => full ⟨part.1, c⟩
      omega
    · rw [ite_eq_right part] at takes left unpaid
      omega

end Percolator.Core.Proofs.GainsBacked
