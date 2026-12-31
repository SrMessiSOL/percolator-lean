import Percolator.Conditional.Proofs.CustodyCreate
import Percolator.Conditional.Proofs.CustodyMove
import Percolator.Conditional.Proofs.Books
import Percolator.Reward.Proofs.ScalarFacts

/-! The token amounts and the position changes agree in natural numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.Custody
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.Query
open Percolator.Conditional.Custody.Move Percolator.Conditional.Audit.Custody
open Percolator.Conditional.Proofs.CustodyMove

theorem depositQuoteRow : ((11 : UInt8), exactly count
    (Handler.entryPda gate (move 11 false false) Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : depositQuote = exactly count
      (Handler.entryPda gate (move 11 false false) Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem depositCoinRow : ((12 : UInt8), exactly count
    (Handler.entryPda gate (move 12 true false) Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : depositCoin = exactly count
      (Handler.entryPda gate (move 12 true false) Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem withdrawQuoteRow : ((13 : UInt8), exactly count
    (Handler.entryPda gate (move 13 false true) Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : withdrawQuote = exactly count
      (Handler.entryPda gate (move 13 false true) Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem withdrawCoinRow : ((14 : UInt8), exactly count
    (Handler.entryPda gate (move 14 true true) Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : withdrawCoin = exactly count
      (Handler.entryPda gate (move 14 true true) Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem readBack (coin : Bool) (p : Position) (x : UInt64) :
    balance coin (update coin p x) = x := by cases coin <;> rfl

private theorem credit {v : View} {r : Plan} {slot : UInt64}
    (ok : (transferPlan false v slot).eval = .ok r) :
    v.outcome = 0 ∧ slot < v.deadline ∧ 0 < r.amount ∧ r.amount = v.requested ∧
    r.balance = v.balance + r.amount ∧ r.balance.toNat = v.balance.toNat + r.amount.toNat ∧
    r.claims.toNat = v.claims.toNat + (if v.coin then 0 else r.amount).toNat := by
  simp only [transferPlan, Bool.false_eq_true, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
    Scalar.eval_ok_require, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨active, early⟩, positive, total, sum, claims, inc, rfl⟩ := ok
  have exactSum := Percolator.Reward.Proofs.Scalar.add_ok sum
  refine ⟨active, early, positive, rfl, ?_, exactSum.1, (Books.sum_ok _ _ _).mp inc⟩
  exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt exactSum.2]; exact exactSum.1)

private theorem debit {v : View} {r : Plan} {slot : UInt64}
    (ok : (transferPlan true v slot).eval = .ok r) :
    (v.outcome = 3 ∨ ((v.outcome = 1 ∨ v.outcome = 2) ∧ v.pending = 0)) ∧
    0 < r.amount ∧ r.amount = v.balance ∧ r.balance = 0 ∧
    r.claims.toNat + (if v.coin then 0 else r.amount).toNat = v.claims.toNat := by
  simp only [transferPlan, ↓reduceIte, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    exists_unit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨closed, positive, claims, dec, rfl⟩ := ok
  exact ⟨closed, positive, rfl, rfl, (Books.sub_ok _ _ _).mp dec⟩

private theorem effect {op : UInt8} {coin out : Bool}
    (row : (op, exactly count (Handler.entryPda gate (move op coin out) Err.invalidArgument)
      Err.invalidArgument) ∈ rows)
    (bound : ∀ s t, (move op coin out s t).toUpdateN.Bounded) :
    Effect op coin out := by
  refine ⟨Attempt.exactlyOf (inner := Handler.entryPda gate (move op coin out) Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed (Program.routes row) ok), ?_⟩
  intro d ok
  obtain ⟨diff, bindings, frame, data, len, r, plan, after, kept, cfg, call, moved⟩ :=
    delivered d coin out row bound ok
  have fields : (reward d).after = { (reward d).before with pendingClaims := (reward d).after.pendingClaims } := by
    rw [cfg]
  refine ⟨diff, bindings, frame, data, r.amount, ?_⟩
  have next : balance coin (trader d).after = r.balance := by rw [after, readBack]
  cases out
  · obtain ⟨active, early, positive, requested, sum, total, inc⟩ := credit plan
    change r.balance.toNat = (balance coin (trader d).before).toNat + r.amount.toNat at total
    change r.balance = balance coin (trader d).before + r.amount at sum
    have left : Units d d.committed wallet + r.amount.toNat = Units d d.c wallet := moved.left
    have arrived : Units d d.committed vault = Units d d.c vault + r.amount.toNat := moved.arrived
    refine ⟨positive, ?_, call, moved, ?_, ?_, kept, fields, ?_⟩
    · rw [ite_eq_right (by decide : ¬ false = true)]
      exact ⟨len, active, early, requested, by rw [after, sum]⟩
    · rw [next, total]
      omega
    · rw [next, total]
      omega
    · rw [cfg, after]
      cases coin
      · change r.balance.toNat = (trader d).before.cash.toNat + r.amount.toNat at total
        change r.claims.toNat = (reward d).before.pendingClaims.toNat + r.amount.toNat at inc
        change r.claims.toNat + (trader d).before.cash.toNat = (reward d).before.pendingClaims.toNat + r.balance.toNat
        omega
      · exact inc
  · obtain ⟨closed, positive, full, zero, dec⟩ := debit plan
    change r.amount = balance coin (trader d).before at full
    have left : Units d d.committed vault + r.amount.toNat = Units d d.c vault := moved.left
    have arrived : Units d d.committed wallet = Units d d.c wallet + r.amount.toNat := moved.arrived
    refine ⟨positive, ?_, call, moved, ?_, ?_, kept, fields, ?_⟩
    · rw [ite_eq_left (rfl : true = true)]
      exact ⟨len, closed, full, by rw [after, zero]⟩
    · rw [next, zero, ← full]
      exact arrived
    · rw [next, zero, ← full]
      exact left
    · rw [cfg, after, zero]
      cases coin
      · change r.amount = (trader d).before.cash at full
        change r.claims.toNat + r.amount.toNat = (reward d).before.pendingClaims.toNat at dec
        rw [full] at dec
        exact dec
      · exact dec

theorem deposits : Deposits :=
  ⟨effect depositQuoteRow Reads.depositQuoteBounded, effect depositCoinRow Reads.depositCoinBounded⟩

theorem withdrawals : Withdrawals :=
  ⟨effect withdrawQuoteRow Reads.withdrawQuoteBounded, effect withdrawCoinRow Reads.withdrawCoinBounded⟩

theorem promises : Promises := ⟨CustodyCreate.created, deposits, withdrawals⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.Custody."

end Percolator.Conditional.Proofs.Custody
