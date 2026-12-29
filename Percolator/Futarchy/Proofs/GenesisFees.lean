import Percolator.Futarchy.Audit.GenesisFees
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis.Begin
open Percolator.Rec (Market)
open Percolator.Reward.Rec (Reward)

theorem genesisFeeSource : GenesisFeeSource := by
  intro a
  dsimp only
  intro h
  svm_query_ok [feeSource, Market.q.marketId, Market.q.dex, Market.q.insuranceAuth,
    Market.q.bufferAuth, Market.q.rewardRecipient] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨c, d, m, id, ins, buf, auth⟩ := h
  exact ⟨of_decide_eq_true c, of_decide_eq_true d, of_decide_eq_true m, id,
    of_decide_eq_true ins, of_decide_eq_true buf, of_decide_eq_true auth⟩

theorem genesisFeeDestination : GenesisFeeDestination := by
  intro a
  dsimp only
  intro h
  svm_query_ok [auction, Reward.q.percProg, Reward.q.dex, Reward.q.market,
    Reward.q.marketId, Reward.q.quoteMint, Reward.q.targetMint, Market.q.dex, Market.q.marketId] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨c, d, m, id, q, coin⟩ := h
  exact ⟨of_decide_eq_true c, of_decide_eq_true d, of_decide_eq_true m, id,
    of_decide_eq_true q, of_decide_eq_true coin⟩

theorem genesisFeeAuthority : GenesisFeeAuthority := ⟨rfl, rfl, rfl⟩

end Percolator.Futarchy.Proofs
