import Percolator.Futarchy.Audit.CoupledMath
import Percolator.Futarchy.Proofs.SpotMath

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator.Futarchy.Live Percolator.Futarchy.LP Percolator.Futarchy.Audit

private theorem product_checked (s t : Leg)
    (h : productOK s.base s.quote t.base t.quote = true) : curveHolds s t := by
  simp only [productOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, gt_iff_lt] at h
  obtain ⟨⟨⟨_, _⟩, x⟩, y⟩ := h.1
  refine ⟨x, y, ?_⟩
  rw [← mulHi64_mul_exact, ← mulHi64_mul_exact t.base t.quote]
  have lim := UInt64.toNat_lt (s.base * s.quote)
  rcases h.2 with high | ⟨same, low⟩
  · rw [UInt64.lt_iff_toNat_lt] at high
    omega
  · rw [same]
    exact Nat.add_le_add_left (UInt64.le_iff_toNat_le.mp low) _

private theorem total_checked {a f b g out : UInt64}
    (h : (total a f b g).eval = .ok out) :
    out.toNat = a.toNat + f.toNat + (b.toNat + g.toNat) := by
  simp only [total, Scalar.eval_ok_bind, checkedAdd_eval_ok_iff] at h
  obtain ⟨x, ⟨_, _, hx⟩, y, ⟨_, _, hy⟩, _, _, ho⟩ := h
  rw [ho, hx, hy]

private theorem conserved (s a t b : Leg) (i o : UInt64) {u : Unit}
    (h : (conserve s a t b i o).eval = .ok u) : paidInFull false s a t b i o := by
  simp only [conserve, Scalar.eval_ok_bind, checkedAdd_eval_ok_iff, checkedSub_eval_ok_iff,
    Scalar.eval_ok_require, beq_iff_eq] at h
  obtain ⟨x, hx, y, hy, v, hv, w, hw, p, ⟨_, _, hp⟩, r, ⟨le, _, hr⟩, _, rfl, rfl⟩ := h
  rw [total_checked hv, total_checked hx] at hp
  rw [total_checked hw, total_checked hy] at hr
  rw [total_checked hy] at le
  exact ⟨hp, (congrArg (· + o.toNat) hr).trans (Nat.sub_add_cancel le)⟩

private theorem orient_curve (buy : Bool) (p q : Leg)
    (h : curveHolds (orient buy p) q) : curveHolds p (orient buy q) := by
  cases buy
  · exact h
  · refine ⟨h.2.1, h.1, ?_⟩
    rw [Nat.mul_comm, Nat.mul_comm (orient true q).base.toNat]
    exact h.2.2

private theorem orient_flow (buy : Bool) (p q r s : Leg) (paid out : UInt64)
    (h : paidInFull false (orient buy p) (orient buy q) r s paid out) :
    paidInFull buy p q (orient buy r) (orient buy s) paid out := by
  cases buy <;> exact h

private theorem denormalize (p : Pools) (market : UInt8) (buy : Bool) (gross out : UInt64) (x y w : Leg)
    (hm : market ≤ 2) :
    let spot := market == 0
    let fail := market == 2
    let z := orient buy p.spot
    let a := orient buy (pick fail p.fail p.pass)
    let b := orient buy (pick fail p.pass p.fail)
    let s := orient buy x
    let c := orient buy (pick fail w y)
    let d := orient buy (pick fail y w)
    curveHolds z x → curveHolds a y → curveHolds b w →
    paidInFull false z a x y gross out →
    paidInFull false z b x w (selectWord spot gross 0) (selectWord spot out 0) →
    curveHolds p.spot s ∧ curveHolds p.pass c ∧ curveHolds p.fail d ∧
    paidInFull buy p.spot p.pass s c (if market = 2 then 0 else gross) (if market = 2 then 0 else out) ∧
    paidInFull buy p.spot p.fail s d (if market = 1 then 0 else gross) (if market = 1 then 0 else out) := by
  have bound : market.toNat ≤ 2 := UInt8.le_iff_toNat_le.mp hm
  have ns : market.toNat = 0 ∨ market.toNat = 1 ∨ market.toNat = 2 := by omega
  have ids : market = 0 ∨ market = 1 ∨ market = 2 :=
    ns.imp UInt8.toNat_inj.mp (Or.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp)
  dsimp only
  intro hz ha hb hc hd
  have z := orient_curve buy _ _ hz
  have a := orient_curve buy _ _ ha
  have b := orient_curve buy _ _ hb
  have c := orient_flow buy _ _ _ _ _ _ hc
  have d := orient_flow buy _ _ _ _ _ _ hd
  rcases ids with rfl | rfl | rfl
  · exact ⟨z, a, b, c, d⟩
  · exact ⟨z, a, b, c, d⟩
  · exact ⟨z, b, a, d, c⟩

theorem coupledTrade : CoupledTrade := by
  intro p market buy gross minimum bps t h
  simp only [trade, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, decide_eq_true_eq] at h
  obtain ⟨_, hm, net, hn, direct, _, _, _, fees, _, _, slip, _, z, _, a, _, b, _, c, _, d, rfl⟩ := h
  exact ⟨hm, (Spot.netIn_ok_iff.mp hn).1, slip, denormalize p market buy gross _ _ _ _ hm
    (product_checked _ _ z) (product_checked _ _ a) (product_checked _ _ b)
    (conserved _ _ _ _ _ _ c) (conserved _ _ _ _ _ _ d)⟩

private theorem grid (p : Book) (spot : Bool) (step : UInt64) (n : Nat)
    (size gain fuel : UInt64) (hn : fuel.toNat = n)
    (fits : size.toNat + n * step.toNat < 2^64) :
    ∃ i : Nat, i ≤ n ∧ (search p spot step size gain fuel).toNat = size.toNat + i * step.toNat := by
  induction n generalizing size gain fuel with
  | zero =>
    have hz : fuel = 0 := UInt64.toNat_inj.mp hn
    subst fuel
    exact ⟨0, Nat.le_refl _, by rw [search]; simp⟩
  | succ n ih =>
    have pos : fuel ≠ 0 := by intro he; rw [he] at hn; simp at hn
    rw [search, dite_eq_right pos]
    dsimp only
    generalize (if spot then spotGain p (size + step) else conditionalGain p (size + step)) = next
    split
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · rw [Nat.succ_mul] at fits
      have hsum : (size + step).toNat = size.toNat + step.toNat := MathAuto.toNat_add_eq (by omega)
      have hf : (fuel - 1).toNat = n := by
        rw [UInt64.toNat_sub_of_le, show (1 : UInt64).toNat = 1 from rfl, hn]
        · simp
        · exact UInt64.le_iff_toNat_le.mpr (by rw [hn]; exact Nat.succ_le_succ (Nat.zero_le _))
      have safe : (size + step).toNat + n * step.toNat < 2^64 := by omega
      obtain ⟨i, hi, eq⟩ := ih (size + step) next (fuel - 1) hf safe
      exact ⟨i + 1, by omega, by rw [eq, Nat.succ_mul, hsum]; omega⟩

theorem arbitrageSize : ArbitrageSize := by
  intro p spot direct
  dsimp only
  have fits : (0 : UInt64).toNat + 100 * (direct / 100).toNat < 2^64 := by
    rw [UInt64.toNat_div]
    change 0 + 100 * (direct.toNat / 100) < 2^64
    have hi := direct.toNat_lt
    omega
  obtain ⟨i, hi, eq⟩ := grid p spot (direct / 100) 100 0 0 100 rfl fits
  rw [UInt64.toNat_div] at eq
  change (search p spot (direct / 100) 0 0 100).toNat = 0 + i * (direct.toNat / 100) at eq
  rw [Nat.zero_add] at eq
  have bound := Nat.mul_le_mul_right (direct.toNat / 100) hi
  exact ⟨by omega, i, hi, eq⟩

end Percolator.Futarchy.Proofs
