import LeanSVM.Svm.Checker
import Percolator.FutarchyTimedModule

#impl_check Percolator.Futarchy Percolator.Futarchy.Timed.dispatch
  [Percolator.FutarchyModule, Percolator.FutarchyClaimsModule, Percolator.FutarchySpotModule,
   Percolator.FutarchyLPModule, Percolator.FutarchyLiveModule, Percolator.FutarchyTimedModule]
  shared [Percolator.Incentives.Records, Percolator.Governance.Impl.Layout,
    Percolator.Governance.Impl.OpenRealm, Percolator.Governance.Impl.Lock, Percolator.Governance.Impl.Propose]
