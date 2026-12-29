import LeanSVM.Svm.Checker
import Percolator.FutarchyLPModule

#impl_check Percolator.Futarchy Percolator.Futarchy.LP.dispatch
  [Percolator.FutarchyModule, Percolator.FutarchyClaimsModule, Percolator.FutarchySpotModule,
   Percolator.FutarchyLPModule]
  shared [Percolator.Incentives.Records, Percolator.Governance.Impl.Layout]
