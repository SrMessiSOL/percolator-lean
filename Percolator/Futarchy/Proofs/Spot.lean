import Percolator.Futarchy.Audit.Spot
import Percolator.Futarchy.Proofs.SpotMath
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.MathAuto
open Percolator.Futarchy.Audit Percolator.Futarchy.Spot

theorem spotOrder : SpotOrder := by
  intro buy sig slot a v
  cases buy <;> simp only [Swap.handler, idle, Bool.false_eq_true, ↓reduceIte] <;>
    svm_query_ok [Pool.q.baseMint, Pool.q.quoteMint, Pool.q.baseVault, Pool.q.quoteVault,
      Pool.q.base, Pool.q.quote, Pool.q.baseFees, Pool.q.quoteFees, Pool.q.bps] <;>
    dsimp (config := { instances := true }) only [Query.Key.get] <;>
    simp [and_assoc] <;> intros
  all_goals
    constructor
    · rintro ⟨a, b, c, d, rest⟩
      exact ⟨of_decide_eq_true a, of_decide_eq_true b, of_decide_eq_true c, of_decide_eq_true d, rest⟩
    · rintro ⟨a, b, c, d, rest⟩
      exact ⟨decide_eq_true a, decide_eq_true b, decide_eq_true c, decide_eq_true d, rest⟩

private theorem fees_ok (a b c : UInt64) :
    (Scalar.add a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  change (DslArith.checkedAdd a b).eval = .ok c ↔ _
  rw [DslArith.checkedAdd_eval_ok_iff]
  refine ⟨fun h => h.2.2, fun eq => ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (toNat_add_eq fits).symm), eq⟩

private theorem price_ok (v : Order) (t : Trade) :
    (price v).eval = .ok t ↔
    (netIn v.gross v.rate).eval = .ok t.net ∧ (amountOut v.x v.y t.net).eval = .ok t.out ∧
    0 < t.out ∧ v.minimum ≤ t.out ∧ t.fees.toNat = v.accrued.toNat + (v.gross - t.net).toNat := by
  simp only [price, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, ge_iff_le, fees_ok]
  constructor
  · rintro ⟨net, hn, out, ho, _, ⟨pos, limit⟩, fees, hf, rfl⟩
    exact ⟨hn, ho, pos, limit, hf⟩
  · rintro ⟨hn, ho, pos, limit, hf⟩
    exact ⟨t.net, hn, t.out, ho, (), ⟨pos, limit⟩, t.fees, hf, rfl⟩

theorem spotPrice : SpotPrice := by
  intro buy sig slot v t
  change (price v).eval = .ok t ↔ _
  rw [price_ok, netIn_ok_iff, amountOut_ok_iff, and_assoc, and_assoc, and_assoc]
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro hn
  have split := (fee_split (netIn_ok_iff.mpr ⟨hb, hn⟩)).1
  rw [toNat_sub_eq (show t.net.toNat ≤ v.gross.toNat by omega)]

theorem spotBalances : SpotBalances := by
  intro buy sig slot v t hx hy h
  obtain ⟨hn, ho, _, _, hf⟩ := (price_ok v t).mp h
  obtain ⟨split, fee⟩ := fee_split hn
  have safe := keeps_reserve (UInt64.lt_iff_toNat_lt.mp hx) (UInt64.lt_iff_toNat_lt.mp hy) ho
  have fit := (amountOut_ok_iff.mp ho).2.1
  rw [UInt64.lt_iff_toNat_lt, toNat_add_eq fit, toNat_sub_eq (Nat.le_of_lt safe)]
  exact ⟨Nat.sub_pos_of_lt safe, constant_product ho, by omega, by omega, by rw [hf, fee]⟩

theorem spotWrites : SpotWrites := by
  intro buy sig slot v t p
  exact ⟨rfl, rfl, rfl⟩

theorem spotCollection : SpotCollection := by
  intro isQuote sig slot a v p
  dsimp only
  intro read
  cases isQuote <;> simp only [Sweep.handler, idle, custody, Bool.false_eq_true, ↓reduceIte] at read <;>
    svm_query_ok [Pool.q.baseMint, Pool.q.quoteMint, Pool.q.baseVault, Pool.q.quoteVault,
      Pool.q.baseTreasury, Pool.q.quoteTreasury, Pool.q.dao, Pool.q.baseFees, Pool.q.quoteFees] at read
  all_goals
    dsimp (config := { instances := true }) only [Query.Key.get] at read
    obtain ⟨_, _, mint, vault, treasury, ⟨_, owner, _⟩, pos, rfl⟩ := read
    exact ⟨of_decide_eq_true mint, of_decide_eq_true vault, of_decide_eq_true treasury,
      of_decide_eq_true owner, pos, rfl, rfl, rfl, rfl⟩

end Percolator.Futarchy.Proofs
