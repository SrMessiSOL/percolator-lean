import LeanSVM.Svm.Checker
import Percolator.FutarchyLiveModule

#impl_check Percolator.Futarchy Percolator.Futarchy.Live.dispatch
  [Percolator.FutarchyModule, Percolator.FutarchyClaimsModule, Percolator.FutarchySpotModule,
   Percolator.FutarchyLPModule, Percolator.FutarchyLiveModule]
  shared [Percolator.Incentives.Records, Percolator.Governance.Impl.Layout]
