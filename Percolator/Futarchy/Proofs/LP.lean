import Percolator.Futarchy.Audit.LP
import Percolator.Futarchy.Proofs.LPMath
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery
open Percolator.Futarchy.Audit Percolator.Futarchy.LP Percolator.Incentives
open Percolator.Futarchy.Spot (Pool idle)
open Percolator.Futarchy.Claims (Vault)

theorem lpInventory : LPInventory := by
  intro n a p x y v
  dsimp only
  intro read
  svm_query_ok [inventory, Pool.q.baseVault, Pool.q.quoteVault, Pool.q.baseMint, Pool.q.quoteMint,
    Pool.q.base, Pool.q.quote, Pool.q.baseFees, Pool.q.quoteFees, Pool.q.bump] at read
  dsimp (config := { instances := true }) only [Query.Key.get] at read
  obtain ⟨hx, hy, _, _, _, _, rfl⟩ := read
  exact ⟨of_decide_eq_true hx, of_decide_eq_true hy, rfl⟩

theorem lpWallet : LPWallet := by
  intro n a acct vault mint read
  svm_query_ok [wallet] at read
  dsimp (config := { instances := true }) only [Query.Key.get] at read
  obtain ⟨_, m, auth, _, state, _⟩ := read
  exact ⟨of_decide_eq_true m, of_decide_eq_true auth, state⟩

theorem lpLaunchBinding : LPLaunchBinding := by
  intro slot a v
  dsimp only
  intro read
  svm_query_ok [launchHandler, launchWith, idle, Decision.q.outcome, Decision.q.liquidityGap, Decision.q.proposal,
    Decision.q.realm, Decision.q.proposalId, Decision.q.endSlot, Pool.q.dao, GovProposal.q.passed,
    GovProposal.q.pad, GovProposal.q.actionKind, GovProposal.q.realm, GovProposal.q.proposalId,
    GovProposal.q.votingEndSlot, Vault.q.decision, Vault.q.collateralMint, Pool.q.baseMint,
    Pool.q.quoteMint, Pool.q.minBase, Pool.q.minQuote, readKey] at read
  dsimp (config := { instances := true }) only [Query.Key.get] at read
  obtain ⟨_, status, pending, _, _, passed, pad, _, proposal, dao, realm, number, deadline,
    x, y, mx, my, p, f, u, w, assets, ha, rfl⟩ := read
  exact ⟨status, pending, passed, pad, of_decide_eq_true proposal, of_decide_eq_true dao,
    of_decide_eq_true realm, number, deadline, of_decide_eq_true x, of_decide_eq_true y,
    of_decide_eq_true mx, of_decide_eq_true my, p, f, u, w, ha,
    by rw [← (lpInventory _ _ _ _ _ _ ha).2.2]; rfl⟩

theorem lpCloseBinding : LPCloseBinding := by
  intro slot a v
  dsimp only
  intro read
  svm_query_ok [closeHandler, cleared, Pool.q.passCoin, Pool.q.failCoin, Pool.q.passCash, Pool.q.failCash,
    Pool.q.decision, Decision.q.realm, Pool.q.dao, Pool.q.passBase,
    Pool.q.passQuote, Pool.q.passBaseFees, Pool.q.passQuoteFees, Pool.q.failBase, Pool.q.failQuote,
    Pool.q.failBaseFees, Pool.q.failQuoteFees, Decision.q.outcome] at read
  dsimp (config := { instances := true }) only [Query.Key.get] at read
  obtain ⟨_, status, market, dao, ⟨pc, a1⟩, ⟨fc, a2⟩, ⟨pq, a3⟩, ⟨fq, a4⟩, assets, ha, rfl⟩ := read
  exact ⟨status, of_decide_eq_true market, of_decide_eq_true dao, of_decide_eq_true pc, a1,
    of_decide_eq_true fc, a2, of_decide_eq_true pq, a3, of_decide_eq_true fq, a4, ha,
    by rw [← (lpInventory _ _ _ _ _ _ ha).2.2]; rfl⟩

private theorem backed_iff (v : Inventory) (s : Leg) :
    (backed v s).eval = .ok () ↔ covered v s := by
  simp only [backed, covered, Scalar.eval_ok_bind, Scalar.eval_ok_require, checkedAdd_eval_ok_iff,
    decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨_, ⟨_, _, hx⟩, _, ⟨_, _, hy⟩, _, x, y⟩
    exact ⟨hx ▸ x, hy ▸ y⟩
  · rintro ⟨x, y⟩
    have hx := Nat.lt_of_le_of_lt x v.baseBalance.toNat_lt
    have hy := Nat.lt_of_le_of_lt y v.quoteBalance.toNat_lt
    exact ⟨_, ⟨hx, rfl, MathAuto.toNat_add_eq hx⟩, _, ⟨hy, rfl, MathAuto.toNat_add_eq hy⟩,
      (), by rw [MathAuto.toNat_add_eq hx]; exact x, by rw [MathAuto.toNat_add_eq hy]; exact y⟩

private theorem has_backing (v : Inventory) (s : Leg) :
    (∃ u, (backed v s).eval = .ok u) ↔ covered v s :=
  ⟨fun ⟨(), h⟩ => (backed_iff v s).mp h, fun h => ⟨(), (backed_iff v s).mpr h⟩⟩

theorem lpBacking : LPBacking := by
  constructor
  · intro slot v t
    simp [launchHandler, launchWith, Scalar.eval_ok_bind, Scalar.eval_ok_require, has_backing]
  · intro slot v s
    simp [closeHandler, Scalar.eval_ok_bind, Scalar.eval_ok_pure, has_backing]

theorem lpWrites : LPWrites := by
  exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

theorem lpBounds : LPBounds := by
  intro slot
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsl_bounded launchHandler slot
  · dsl_safe launchHandler slot
  · dsl_bounded closeHandler slot
  · dsl_safe closeHandler slot

theorem lpRedemption : LPRedemption := by
  intro isQuote sig slot a p
  dsimp only
  intro read
  cases isQuote <;> simp only [Redeem.handler, Bool.false_eq_true, ↓reduceIte] at read <;>
    svm_query_ok [Pool.q.decision, Pool.q.baseClaims, Pool.q.quoteClaims,
      Pool.q.baseVault, Pool.q.quoteVault, Pool.q.passCoin, Pool.q.failCoin,
      Pool.q.passCash, Pool.q.failCash] at read
  all_goals
    dsimp (config := { instances := true }) only [Query.Key.get] at read
    obtain ⟨_, active, market, record, vault, yes, no⟩ := read
    exact ⟨active, of_decide_eq_true market, of_decide_eq_true record, of_decide_eq_true vault,
      of_decide_eq_true yes, of_decide_eq_true no, rfl⟩

theorem lpRedemptionBounds : LPRedemptionBounds := by
  intro isQuote sig slot
  constructor
  · cases isQuote
    · dsl_bounded Redeem.handler false sig slot
    · dsl_bounded Redeem.handler true sig slot
  · dsl_safe Redeem.handler isQuote sig slot

end Percolator.Futarchy.Proofs
