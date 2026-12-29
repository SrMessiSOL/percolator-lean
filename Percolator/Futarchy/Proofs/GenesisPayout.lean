import Percolator.Futarchy.Audit.GenesisPayout
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

theorem genesisPayoutWindow : GenesisPayoutWindow := by
  intro n b v m auth bump a w
  dsimp only
  intro h
  svm_query_ok [payoutWindow, Book.q.phase, Book.q.bump, Book.q.mint, Book.q.vault,
    Book.q.remaining, Book.q.deadline, Spot.custody] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, phase, found, mint, vault, _, ⟨asset, owner, _⟩, backing, rfl⟩ := h
  exact ⟨len, phase, found, of_decide_eq_true mint, of_decide_eq_true vault,
    of_decide_eq_true asset, of_decide_eq_true owner, backing, rfl, rfl⟩

theorem genesisPayoutRecipient : GenesisPayoutRecipient := by
  intro sig slot a v
  dsimp only
  intro h
  svm_query_ok [claimHandler, Entry.q.plan, Entry.q.claimed, Entry.q.lp, Entry.q.recipient,
    Entry.q.amount, Book.q.winner, Book.q.lpVault, Book.q.lpAuthority] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨w, read, plan, fresh, kind, mint, live, allow, rfl⟩ := h
  refine ⟨read, of_decide_eq_true plan, fresh, rfl, rfl, of_decide_eq_true mint, live, rfl, ?_⟩
  simp only [Claim.permitted, beq_iff_eq] at allow
  split at allow
  · rename_i lp
    simp only [Bool.and_eq_true] at allow
    exact .inr ⟨lp, of_decide_eq_true allow.1.1, of_decide_eq_true allow.1.2,
      of_decide_eq_true allow.2⟩
  · rename_i other
    simp only [Bool.and_eq_true] at allow
    have zero : ∀ i : UInt8, i ≤ 1 → i ≠ 1 → i = 0 := by
      intro i le ne
      have hlo : i.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp le
      have hn : i.toNat ≠ 1 := fun h => ne (UInt8.toNat_inj.mp h)
      exact UInt8.toNat_inj.mp (show i.toNat = 0 by omega)
    exact .inl ⟨zero _ kind other, allow.1.1, of_decide_eq_true allow.1.2,
      of_decide_eq_true allow.2⟩

theorem genesisPayoutAmount : GenesisPayoutAmount := by
  intro sig slot v left
  simp only [claimHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    DslArith.checkedSub_eval_ok_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨_, before, _, positive, _, _, sub⟩
    exact ⟨before, positive, by omega⟩
  · rintro ⟨before, positive, total⟩
    have bound : v.amount.toNat ≤ v.window.remaining.toNat := by omega
    refine ⟨(), before, (), positive, bound, ?_, by omega⟩
    apply UInt64.toNat_inj.mp
    rw [MathAuto.toNat_sub_eq bound]
    omega

theorem genesisPayoutConservation : GenesisPayoutConservation := by
  intro initial left paid h
  induction h with
  | start => exact Nat.zero_add _
  | @claim v paid sig slot left _ success ih =>
    have debit := ((genesisPayoutAmount sig slot v left).mp success).2.2
    omega

theorem genesisPayoutTransfer : GenesisPayoutTransfer :=
  fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem genesisPayoutBurn : GenesisPayoutBurn := by
  intro sig slot v p
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp [expireHandler, Scalar.eval_ok_require]

theorem genesisPayoutBounds : GenesisPayoutBounds := by
  intro sig other slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded claimHandler sig slot
  · dsl_safe claimHandler sig slot
  · dsl_bounded expireHandler other slot
  · dsl_safe expireHandler other slot

end Percolator.Futarchy.Proofs
