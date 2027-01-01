import LeanSVM.Svm.Checker
import Percolator.Conditional.Program

#impl_check Percolator.Conditional Percolator.Conditional.dispatch
  [Percolator.Conditional.Program, Percolator.RewardModule]
  shared [Percolator.Layout, Percolator.Records, Percolator.Incentives.Records,
    Percolator.Reward.Records, Percolator.Reward.Impl.Layout, Percolator.Reward.Impl.InitReward,
    Percolator.Reward.Impl.Market, Percolator.Reward.Impl.Collect,
    Percolator.Reward.Impl.StartEpoch, Percolator.Reward.Impl.SubmitBid,
    Percolator.Reward.Impl.SettleEpoch, Percolator.Reward.Impl.ClaimQuote,
    Percolator.Governance.Impl.Layout, Percolator.Governance.Impl.Lock,
    Percolator.Governance.Impl.OpenRealm, Percolator.Governance.Impl.Propose]
