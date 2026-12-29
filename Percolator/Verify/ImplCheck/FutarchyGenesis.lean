import LeanSVM.Svm.Checker
import Percolator.FutarchyGenesisModule

#impl_check Percolator.Futarchy Percolator.Futarchy.Genesis.dispatch
  [Percolator.FutarchyModule, Percolator.FutarchyClaimsModule, Percolator.FutarchySpotModule,
   Percolator.FutarchyLPModule, Percolator.FutarchyLiveModule, Percolator.FutarchyTimedModule,
   Percolator.FutarchyGenesisModule]
  shared [Percolator.Layout, Percolator.Records, Percolator.Reward.Impl.Layout, Percolator.Reward.Records,
    Percolator.Incentives.Records, Percolator.Governance.Impl.Layout,
    Percolator.Governance.Impl.OpenRealm, Percolator.Governance.Impl.Lock, Percolator.Governance.Impl.Propose]
