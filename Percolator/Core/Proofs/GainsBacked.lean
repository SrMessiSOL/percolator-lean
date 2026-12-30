import Percolator.Core.Proofs.PortfolioAmounts
import Percolator.Core.Impl.PotPayout

/-!
# The money behind unpaid gains (percolator-lean#478), for one step of the market's money

`V` is what a set of traders is still owed together. It is at most what the market owes. The money behind it is
`min (fundsOf t p) V`. `Keeps` says: a step lowers it by at most `gone`, which is what the step paid to the set and
what a loss took from the set's unpaid gains. Such steps chain (`Keeps.trans`), so it holds for any number of them.
-/
set_option autoImplicit false
namespace Percolator.Core.Proofs.GainsBacked
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.Settle
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.Portfolio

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

/-! ### The two changes of the insurance: a deposit, and Op 9 -/

/-- More insurance does not lower what the market can pay. -/
theorem more_insurance {t : Terms} {p : Pool} {more : UInt64} (h : p.insurance.toNat ≤ more.toNat) :
    fundsOf t p ≤ fundsOf t { p with insurance := more } := by
  unfold fundsOf
  dsimp only
  have : min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 ≤
      min (more.toNat + p.lent.toNat) (2 ^ 64 - 1) * t.lendBps.toNat / 10000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  omega

/-- `poolFunds` gives what `fundsOf` says. -/
theorem poolFunds_is {t : Terms} {p : Pool} {funds : UInt64} (h : (poolFunds t p).eval = .ok funds) :
    funds.toNat = fundsOf t p := by
  simp only [poolFunds, Scalar.eval_ok_bind] at h
  obtain ⟨limit, h1, h2⟩ := h
  have b := p.insurance.toNat_lt
  have m := sub_toNat (a := most) (b := p.insurance) (by rw [most_toNat]; omega)
  rw [most_toNat] at m
  have l := least_toNat p.lent (most - p.insurance)
  have a := add_toNat (a := p.insurance) (b := least p.lent (most - p.insurance)) (by omega)
  have full : (p.insurance + least p.lent (most - p.insurance)).toNat =
      min (p.insurance.toNat + p.lent.toNat) (2 ^ 64 - 1) := by omega
  have e1 := (bpsFloor_exact h1).2.1
  rw [full] at e1
  have e2 := (checkedAdd_exact h2).2.2
  rw [least_toNat, excess_toNat, e1] at e2
  rw [e2]
  rfl

/-- **Op 9.** After a withdrawal that `PotPayout.left` allows for insurance, the market can pay toward what it owes no less than
before. So `insurance_changed` applies. -/
theorem withdrawn {v : Percolator.Core.Impl.PotPayout.Seen} {rest : UInt64}
    (h : (Percolator.Core.Impl.PotPayout.left Percolator.Core.Impl.PotPayout.insuranceStays v).eval = .ok rest) :
    let t : Terms := ⟨0, 0, 0, 0, v.lendBps, false⟩
    rest.toNat = v.held.toNat - v.amount.toNat ∧
    min v.owed.toNat (fundsOf t ⟨v.cash, v.held, v.owed, v.lent⟩) ≤ fundsOf t ⟨v.cash, rest, v.owed, v.lent⟩ := by
  intro t
  simp only [Percolator.Core.Impl.PotPayout.left, Percolator.Core.Impl.PotPayout.insuranceStays,
    Percolator.Core.Impl.PotPayout.funds, Scalar.eval_ok_bind,
    Scalar.eval_ok_require, Scalar.eval_ok_pure, decide_eq_true_eq] at h
  obtain ⟨-, fits, r, hr, -, ⟨before, hb, after, ha, stays⟩, rfl⟩ := h
  have e : v.amount ≤ v.held ∧ v.held - v.amount = r := by
    simp only [Scalar.sub] at hr
    split at hr
    · rename_i le
      exact ⟨le, Except.ok.inj hr⟩
    · contradiction
  obtain ⟨le, rfl⟩ := e
  have := sub_toNat (a := v.held) (b := v.amount) (UInt64.le_iff_toNat_le.mp le)
  have eb := poolFunds_is hb
  have ea := poolFunds_is ha
  have := least_toNat v.owed before
  rw [UInt64.le_iff_toNat_le] at stays
  dsimp only [t]
  omega

end Percolator.Core.Proofs.GainsBacked
