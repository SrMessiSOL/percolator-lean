import Percolator.Futarchy.Audit.ClaimFlow
import Percolator.Futarchy.Proofs.ClaimMath
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Futarchy.Audit Percolator.Futarchy.Claims

theorem claimInputs : ClaimInputs := by
  intro l op q sig slot a v
  dsimp only
  intro read
  svm_query_ok [Move.handler, Move.owned, Move.writableTokens, Vault.q.decision, Vault.q.collateralMint, Vault.q.collateralVault,
    Vault.q.passMint, Vault.q.failMint, Vault.q.locked, Decision.q.outcome] at read
  dsimp (config := { instances := true }) only [Query.Key.get] at read
  obtain ⟨len, status, market, mint, escrow, yes, no, ⟨c, cu⟩, ⟨p, pu⟩, ⟨f, fu⟩, _, _, qty, rfl⟩ := read
  exact ⟨len, status, of_decide_eq_true market, of_decide_eq_true mint, of_decide_eq_true escrow,
    of_decide_eq_true yes, of_decide_eq_true no, ⟨of_decide_eq_true c, of_decide_eq_true cu⟩,
    ⟨of_decide_eq_true p, of_decide_eq_true pu⟩, ⟨of_decide_eq_true f, of_decide_eq_true fu⟩,
    qty, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem claimWrites : ClaimWrites := by
  intro l op q sig slot v t
  exact ⟨.tail _ (.head _), .tail _ (.tail _ (.head _)), rfl, rfl, rfl⟩

theorem claimPairs : ClaimPairs := by
  intro issue sig slot a v t
  dsimp only
  intro read compute
  cases issue
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, qty, locked, outcome, _⟩ :=
      claimInputs 9 4 (arg 1) sig slot a v read
    have amount : byteArrayReadU64 a.ix 1 = v.amount := Except.ok.inj qty
    obtain ⟨early, pos, _, _, backing, pay, yes, no⟩ := (mergePair v t).mp compute
    rw [amount, ← locked, ← outcome]
    exact ⟨early, pos, pay, yes, no, backing⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, qty, locked, outcome, _⟩ :=
      claimInputs 9 3 (arg 1) sig slot a v read
    have amount : byteArrayReadU64 a.ix 1 = v.amount := Except.ok.inj qty
    obtain ⟨early, pos, backing, pay, yes, no⟩ := (splitPair v t).mp compute
    rw [amount, ← locked, ← outcome]
    exact ⟨early, pos, pay, yes, no, backing⟩

theorem claimPayout : ClaimPayout := by
  intro sig slot a v t
  dsimp only
  intro read compute
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, locked, outcome, yes, no, _⟩ :=
    claimInputs 1 5 (Query.pure 0) sig slot a v read
  obtain ⟨final, _, backing, pay, p, f⟩ := (redeemWinner v t).mp compute
  rw [← outcome, ← yes, ← no, ← locked]
  exact ⟨final, p, f, pay, backing⟩

theorem claimTransfers : ClaimTransfers := by
  intro l op q sig slot v t p
  dsimp only
  by_cases h : op = 3
  · subst op
    rfl
  · rw [ite_eq_right h]
    simp only [Move.handler, beq_iff_eq, h, ↓reduceIte]
    rfl

end Percolator.Futarchy.Proofs
