import Percolator.Futarchy.Audit.GenesisOpen
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis

private theorem advance (a b c : UInt64) :
    (Scalar.add a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  change (DslArith.checkedAdd a b).eval = .ok c ↔ _
  rw [DslArith.checkedAdd_eval_ok_iff]
  refine ⟨fun h => h.2.2, fun eq => ?_⟩
  have fits : a.toNat + b.toNat < 2 ^ 64 := eq ▸ c.toNat_lt
  exact ⟨fits, UInt64.toNat_inj.mp (eq.trans (MathAuto.toNat_add_eq fits).symm), eq⟩

theorem genesisCalendar : GenesisCalendar := by
  intro sig a slot c
  simp only [Begin.handler, calendar, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, Bool.and_eq_true, decide_eq_true_eq, advance]
  constructor
  · rintro ⟨_, start, _, ⟨pos, bound⟩, _, duration, _, deposit, _, vote, _, trigger, rfl⟩
    exact ⟨start, pos, bound, duration, deposit, vote, trigger⟩
  · rintro ⟨start, pos, bound, duration, deposit, vote, trigger⟩
    exact ⟨(), start, (), ⟨pos, bound⟩, (), duration, c.depositEnd, deposit,
      c.voteEnd, vote, c.triggerEnd, trigger, rfl⟩

theorem genesisLinkedPools : GenesisLinkedPools := by
  intro a
  dsimp only
  intro h
  svm_query_ok [Begin.linked] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨ins, buf, dex, core, market, quote, other, generation⟩ := h
  exact ⟨ins, buf, of_decide_eq_true dex, of_decide_eq_true core, of_decide_eq_true market,
    of_decide_eq_true quote, of_decide_eq_true other, generation⟩

theorem genesisRealm : GenesisRealm := fun _ _ => .tail _ (.head _)

theorem genesisAuctionAccounts : GenesisAuctionAccounts := fun _ _ =>
  ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩

theorem genesisIssue : GenesisIssue := by
  intro sig slot a v
  dsimp only
  intro h
  svm_query_ok [Begin.handler, Spot.custody, DslPubkeyQuery.readKey] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, dao, _, _, _, _, auth, ⟨asset, owner, _⟩, ⟨lpAsset, lpOwner, _⟩, pos, full, empty,
    pools, src, dest, rfl⟩ := h
  exact ⟨of_decide_eq_true dao, pos, rfl, full, empty, of_decide_eq_true asset, of_decide_eq_true owner,
    of_decide_eq_true lpAsset, of_decide_eq_true lpOwner, of_decide_eq_true auth,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, pools, src, dest⟩

theorem genesisInitialBook : GenesisInitialBook := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem genesisBallot : GenesisBallot := ⟨rfl, fun _ _ _ => rfl⟩

theorem genesisOpenBounds : GenesisOpenBounds := by
  intro sig slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded Begin.handler sig slot
  · dsl_safe Begin.handler sig slot
  · dsl_bounded Register.handler slot
  · dsl_safe Register.handler slot

end Percolator.Futarchy.Proofs
