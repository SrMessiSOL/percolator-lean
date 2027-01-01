import Percolator.Conditional.Audit.Reachable
import Percolator.Incentives.Audit.History

/-! # Distributor vetoes with the conditional dispatcher

The distributor uses its ordinary joined histories and deadlines. The
starting governance deployment runs the conditional dispatcher. A veto
must reach the distributor before activation. The linked call from
instruction 22 is covered separately by GovernanceIncentives.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.VetoHistory

def VetoedNeverApplied : Prop := Incentives.VetoedNeverAppliedFor Reachable.OnChain
def VetoStopsRate : Prop := Incentives.VetoStopsRateFor (@Incentives.VetoedLaterFor Reachable.OnChain)
def VetoStopsWeight : Prop := Incentives.VetoStopsWeightFor (@Incentives.VetoedLaterFor Reachable.OnChain)
def VetoStopsAdd : Prop := Incentives.VetoStopsAddFor (@Incentives.VetoedLaterFor Reachable.OnChain)

def TwoVotingPeriodsBeforeAChange : Prop :=
  Incentives.TwoVotingPeriodsBeforeAChangeFor (@Incentives.VetoedLaterFor Reachable.OnChain)

def Promises : Prop :=
  VetoedNeverApplied ∧ VetoStopsRate ∧ VetoStopsWeight ∧ VetoStopsAdd ∧ TwoVotingPeriodsBeforeAChange

end Percolator.Conditional.Audit.VetoHistory
