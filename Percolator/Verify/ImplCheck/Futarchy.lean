import LeanSVM.Svm.Checker
import Percolator.FutarchyModule

#impl_check Percolator.Futarchy Percolator.Futarchy.Timed.dispatch
  [Percolator.FutarchyModule]
  shared [Percolator.Layout, Percolator.Records, Percolator.Reward.Impl.Layout, Percolator.Reward.Records,
    Percolator.Reward.Impl.InitReward, Percolator.Reward.Impl.StartEpoch, Percolator.Reward.Impl.SubmitBid,
    Percolator.Reward.Impl.SettleEpoch, Percolator.Reward.Impl.ClaimQuote, Percolator.Incentives.Records, Percolator.Governance.Impl.Layout,
    Percolator.Governance.Impl.OpenRealm, Percolator.Governance.Impl.Lock, Percolator.Governance.Impl.Propose]
