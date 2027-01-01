import Percolator.Conditional.Audit.VetoHistory
import Percolator.Conditional.Proofs.Reachable
import Percolator.Incentives.Proofs.TwoPeriods

/-! # The distributor's veto proofs applied to conditional governance -/
set_option autoImplicit false
namespace Percolator.Conditional.Proofs.VetoHistory
open Percolator.Conditional.Audit.VetoHistory

/-- Each prefix reaches another deployed state. Proposal identity and
    status transitions therefore hold on the following segment. -/
theorem rules : Incentives.VetoHistoryRules Audit.Reachable.OnChain := by
  intro gov _ _ _ _ _ start before after
  exact Reachable.keeps (Reachable.later start before) after

theorem vetoedNeverApplied : VetoedNeverApplied := Incentives.vetoedNeverAppliedFor rules
theorem vetoStopsRate : VetoStopsRate := Incentives.vetoStopsRateFor rules
theorem vetoStopsWeight : VetoStopsWeight := Incentives.vetoStopsWeightFor rules
theorem vetoStopsAdd : VetoStopsAdd := Incentives.vetoStopsAddFor rules

theorem periods : Incentives.KeepsPeriod Audit.Reachable.OnChain := by
  intro gov c z es r start path owner size tag
  have live := (Reachable.built start).2.realmLive r owner size tag
  exact ((Reachable.along start path).realms r ⟨live, owner, size, tag⟩).2

theorem twoVotingPeriodsBeforeAChange : TwoVotingPeriodsBeforeAChange :=
  Incentives.twoVotingPeriodsBeforeAChangeFor periods

theorem promises : Promises :=
  ⟨vetoedNeverApplied, vetoStopsRate, vetoStopsWeight, vetoStopsAdd, twoVotingPeriodsBeforeAChange⟩

#print axioms vetoedNeverApplied
#print axioms vetoStopsRate
#print axioms vetoStopsWeight
#print axioms vetoStopsAdd
#print axioms twoVotingPeriodsBeforeAChange

end Percolator.Conditional.Proofs.VetoHistory
