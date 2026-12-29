import LeanSVM.Svm.Checker
import Percolator.FutarchyClaimsModule

#impl_check Percolator.Futarchy Percolator.Futarchy.Claims.dispatch
  [Percolator.FutarchyModule, Percolator.FutarchyClaimsModule]
  shared [Percolator.Incentives.Records, Percolator.Governance.Impl.Layout]
