import Percolator.Futarchy.Audit.GenesisHistory
import Percolator.Futarchy.Proofs.GenesisVote
import Percolator.Futarchy.Proofs.GenesisPayout
import Percolator.Futarchy.Proofs.GenesisMarkets
import Percolator.Futarchy.Proofs.Admission

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

theorem genesisExclusiveWinner : GenesisExclusiveWinner := by
  intro a b s t same disjoint first second
  obtain ⟨_, _, _, _, _, _, _, ha⟩ := (genesisMajorities a s).mp first
  obtain ⟨_, _, _, _, _, _, _, hb⟩ := (genesisMajorities b t).mp second
  rw [← same] at hb
  omega

theorem genesisIssueAccounting : GenesisIssueAccounting := by
  intro v rows s t paid w sig entries elected claims date expired
  have closed : w.deadline ≤ t := by
    simpa only [expireHandler, Scalar.eval_ok_require, decide_eq_true_eq] using expired
  rw [date] at closed
  exact ⟨closed, (genesisAllocation v s rows entries elected).trans
    (genesisPayoutConservation v.supply w.remaining paid claims).symm⟩

theorem admissionBalance : AdmissionBalance := by
  intro locked deposits refunds history
  induction history with
  | empty => rfl
  | @lock sig slot total v deposits refunds _ ok ih =>
    have added := ((admissionCredit sig slot total v).mp ok).2.2.2.2
    omega
  | @refund sig slot total v deposits refunds _ ok ih =>
    have removed := ((admissionDebit sig slot total v).mp ok).2.2.2
    omega

theorem genesisNetAdmission : GenesisNetAdmission := by
  intro v slot pair deposits refunds history
  have balance := admissionBalance v.locked deposits refunds history
  have threshold : v.supply.toNat * v.threshold.toNat ≤ v.locked.toNat * 10000 ↔
      refunds + (v.supply.toNat * v.threshold.toNat + 9999) / 10000 ≤ deposits := by omega
  rw [genesisAdmission slot v pair, threshold]

end Percolator.Futarchy.Proofs
