import Percolator.Futarchy.Audit.GenesisMarkets
import Percolator.Futarchy.Proofs.GenesisMath
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis
open Percolator.Futarchy.Spot (Pool)

theorem genesisMandate : GenesisMandate := by
  intro n l book plan pool a
  dsimp only
  intro h
  svm_query_ok [elected, Book.q.phase, Book.q.winner, Plan.q.book, Book.q.pool] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨phase, winner, parent, market⟩ := h
  exact ⟨phase, of_decide_eq_true winner, of_decide_eq_true parent, of_decide_eq_true market⟩

theorem genesisInstalled : GenesisInstalled := by
  intro sig slot a v
  dsimp only
  intro h
  svm_query_ok [installHandler, Book.q.dao, Book.q.mint, Book.q.quote, Book.q.lpVault,
    Book.q.lpAuthority, Entry.q.plan, Entry.q.recipient, Entry.q.lp, Entry.q.claimed,
    Plan.q.lpCoin, Plan.q.quoteTarget, Plan.q.feeBps] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, _, electedOk, dao, m, q, lp, auth, plan, addr, ok, x, y, fee, rfl⟩ := h
  have ⟨kind, paid⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨electedOk, of_decide_eq_true dao, of_decide_eq_true m, of_decide_eq_true q,
    of_decide_eq_true lp, of_decide_eq_true auth, of_decide_eq_true plan, of_decide_eq_true addr,
    eq_of_beq kind, eq_of_beq paid, x, y, fee⟩

theorem genesisLaunchInputs : GenesisLaunchInputs := by
  intro slot a v
  dsimp only
  intro h
  svm_query_ok [gatedHandler, Pool.q.baseMint, Book.q.mint, Pool.q.dao, Book.q.dao,
    Plan.q.stakeBps, Decision.q.lockedCoin] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨electedOk, _, _, m, b, dao, pos, _, prior, rfl⟩ := h
  exact ⟨prior, electedOk, of_decide_eq_true m, of_decide_eq_true b, of_decide_eq_true dao,
    rfl, rfl, rfl, pos⟩

theorem genesisAdmission : GenesisAdmission := by
  intro slot v pair
  simp only [gatedHandler, Scalar.eval_ok_bind, exists_unit]
  rw [genesisStake v.locked v.supply v.threshold, and_assoc, and_assoc]

theorem genesisMarketBounds : GenesisMarketBounds := by
  intro sig slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded installHandler sig slot
  · dsl_safe installHandler sig slot
  · dsl_bounded gatedHandler slot
  · dsl_safe gatedHandler slot

end Percolator.Futarchy.Proofs
