import Percolator.Futarchy.Audit.GenesisFees
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Fees
open Percolator.Rec (Market)

theorem genesisFeeDestination : GenesisFeeDestination := by
  intro a
  dsimp only
  intro h
  svm_query_ok [destination, Entry.q.plan, Entry.q.recipient, Book.q.lpVault, Entry.q.lp,
    Entry.q.claimed, Book.q.quote, Plan.q.quoteVault] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨e, p, r, lp, paid, mint, dest, asset, vault⟩ := h
  exact ⟨e, of_decide_eq_true p, of_decide_eq_true r, lp, paid, of_decide_eq_true mint,
    of_decide_eq_true dest, asset, vault⟩

theorem genesisFeeSource : GenesisFeeSource := by
  intro a
  dsimp only
  intro h
  svm_query_ok [source, Book.q.insProgram, Book.q.insurance, Book.q.buffer,
    Market.q.marketId, Market.q.dex, Market.q.insuranceAuth, Market.q.bufferAuth,
    Market.q.rewardRecipient] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨prog, pool, _, c, d, m, q, id, dex, ins, buf, auth⟩ := h
  exact ⟨of_decide_eq_true prog, of_decide_eq_true pool, of_decide_eq_true c,
    of_decide_eq_true d, of_decide_eq_true m, of_decide_eq_true q, id, of_decide_eq_true dex,
    of_decide_eq_true ins, of_decide_eq_true buf, of_decide_eq_true auth⟩

theorem genesisFeeInputs : GenesisFeeInputs := by
  intro sig t a v
  dsimp only
  intro h
  svm_query_ok [collect, Market.q.status, Market.q.insurance, Market.q.buffer,
    Plan.q.insuranceFloor, Plan.q.bufferFloor, Market.q.rewardAccrued, Plan.q.quoteTarget] at h
  obtain ⟨_, d, s, rfl⟩ := h
  exact ⟨d, s, rfl⟩

theorem genesisFeePayment : GenesisFeePayment := by
  intro v t amount h
  simp only [payment, Scalar.eval_ok_bind, exists_unit, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨active, insurance, buffer, pos, gap, rfl⟩ := h
  refine ⟨active, insurance, buffer, ?_⟩
  have p := UInt64.lt_iff_toNat_lt.mp pos
  have g := UInt64.lt_iff_toNat_lt.mp gap
  have sub : (v.target - v.balance).toNat = v.target.toNat - v.balance.toNat := by
    rw [UInt64.toNat_sub_of_le]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt g)
  simp only [apply_ite UInt64.toNat, UInt64.lt_iff_toNat_lt, sub]
  split
  · rename_i lt
    rw [Nat.min_eq_left (Nat.le_of_lt lt)]
    omega
  · rename_i ge
    rw [Nat.min_eq_right (Nat.le_of_not_gt ge)]
    omega

theorem genesisFeeInstruction : GenesisFeeInstruction :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem genesisFeeBounds : GenesisFeeBounds := by
  intro sig slot
  constructor
  · dsl_bounded collect sig slot
  · dsl_safe collect sig slot

end Percolator.Futarchy.Proofs
