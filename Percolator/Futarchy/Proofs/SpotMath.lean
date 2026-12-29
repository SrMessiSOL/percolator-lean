import Percolator.Futarchy.Impl.SpotMath
import LeanSVM.Verify.QueryUpdate

/-! Relate the checked DSL operations to unbounded arithmetic on token atoms. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Spot
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.MathAuto

theorem netIn_ok_iff {gross bps net : UInt64} :
    (netIn gross bps).eval = .ok net ↔
      bps.toNat ≤ 10000 ∧ net.toNat = gross.toNat * (10000 - bps.toNat) / 10000 := by
  change ((checkedSub BPS_DENOM bps).eval >>= fun keep => (bpsFloor gross keep).eval) = .ok net ↔ _
  rw [succeeds_bind]
  constructor
  · rintro ⟨keep, hs, hn⟩
    obtain ⟨hb, _, hk⟩ := checkedSub_exact hs
    exact ⟨hb, hk ▸ (bpsFloor_exact hn).2.1⟩
  · rintro ⟨hb, hn⟩
    have hk : (BPS_DENOM - bps).toNat = 10000 - bps.toNat := toNat_sub_eq hb
    refine ⟨BPS_DENOM - bps, (checkedSub_eval_ok_iff ..).mpr ⟨hb, rfl, hk⟩, ?_⟩
    rw [bpsFloor_eval_ok_iff, hk, ← hn, UInt64.ofNat_toNat]
    exact ⟨net.toNat_lt, rfl, rfl⟩

/-- Every input atom goes to the pool or the DAO. The fee is rounded up once. -/
theorem fee_split {gross bps net : UInt64} (h : (netIn gross bps).eval = .ok net) :
    net.toNat + (gross - net).toNat = gross.toNat ∧
      (gross - net).toNat = (gross.toNat * bps.toNat + 9999) / 10000 := by
  obtain ⟨hb, hn⟩ := netIn_ok_iff.mp h
  rw [Nat.mul_sub] at hn
  have bound := Nat.mul_le_mul_left gross.toNat hb
  have le : net.toNat ≤ gross.toNat := by omega
  rw [toNat_sub_eq le]
  omega

theorem amountOut_ok_iff {x y net out : UInt64} :
    (amountOut x y net).eval = .ok out ↔
      0 < x.toNat + net.toNat ∧ x.toNat + net.toNat < 2 ^ 64 ∧
      out.toNat = net.toNat * y.toNat / (x.toNat + net.toNat) := by
  change ((checkedAdd x net).eval >>= fun d => (mulDivFloor net y d).eval) = .ok out ↔ _
  rw [succeeds_bind]
  constructor
  · rintro ⟨d, hs, ho⟩
    obtain ⟨fits, _, hd⟩ := checkedAdd_exact hs
    obtain ⟨pos, _, eq, _⟩ := mulDivFloor_exact ho
    exact ⟨hd ▸ pos, fits, hd ▸ eq⟩
  · rintro ⟨pos, fits, eq⟩
    have hd : (x + net).toNat = x.toNat + net.toNat := toNat_add_eq fits
    refine ⟨x + net, (checkedAdd_eval_ok_iff ..).mpr ⟨fits, rfl, hd⟩, ?_⟩
    rw [mulDivFloor_eval_ok_iff, hd, ← eq, UInt64.ofNat_toNat]
    exact ⟨pos, out.toNat_lt, rfl, rfl⟩

/-- A direct trade cannot empty a live reserve. -/
theorem keeps_reserve {x y net out : UInt64} (hx : 0 < x.toNat) (hy : 0 < y.toNat)
    (h : (amountOut x y net).eval = .ok out) : out.toNat < y.toNat := by
  obtain ⟨pos, _, eq⟩ := amountOut_ok_iff.mp h
  rw [eq, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm y.toNat]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hy

/-- The new reserves have at least the original product, excluding the DAO fee. -/
theorem constant_product {x y net out : UInt64} (h : (amountOut x y net).eval = .ok out) :
    x.toNat * y.toNat ≤ (x.toNat + net.toNat) * (y.toNat - out.toNat) := by
  obtain ⟨_, _, eq⟩ := amountOut_ok_iff.mp h
  rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm _ out.toNat, eq]
  have bound := Nat.div_mul_le_self (net.toNat * y.toNat) (x.toNat + net.toNat)
  omega

end Percolator.Futarchy.Spot
