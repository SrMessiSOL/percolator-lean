import Percolator.Conditional.Audit.GovernanceFinish
import Percolator.Conditional.Proofs.Finish

/-! # The original decision's settlement is callable on the advertised inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceFinish
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Conditional.Close.Finish Percolator.Conditional.Audit.Finish
open Percolator.Conditional.Audit.GovernanceFinish

private theorem row : ((19 : UInt8), exactly count
    (Handler.entryPda gate Close.handler Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : finishDecision = exactly count
      (Handler.entryPda gate Close.handler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem signedRow (s : PdaSigner (Fin count)) : ((19 : UInt8), exactly count
    (Handler.signedEntry gate (checks s) burnCall nonzero Err.invalidArgument) Err.invalidArgument) ∈ rows :=
  row

private theorem safe (s : PdaSigner (Fin count)) (now : UInt64) : (checks s now).toUpdateN.Safe := by
  refine (checks s now).safe
    (tSpecs := vec3 (Session.account {writable := true})
      (Percolator.Reward.Rec.Reward.account {writable := true}) (proposalSpec true))
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 0, 2, _ => exact Or.inl (List.Mem.tail _ (List.Mem.head _))
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
    | 1, 2, _ => exact Or.inl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | 2, 0, _ => exact Or.inr (List.Mem.tail _ (List.Mem.head _))
    | 2, 1, _ => exact Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | 2, 2, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · match i with
    | 0 => dsl_words
    | 1 => dsl_words
    | 2 => dsl_words

private theorem bounded (s : PdaSigner (Fin count)) (now : UInt64) : (checks s now).toUpdateN.Bounded :=
  Reads.finishDecisionBounded s now

private theorem sized : Handler.WellSized burnCall := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [burnCall, Close.burnSpec, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

private theorem added {a b c : UInt64} :
    (Query.Scalar.add a b).eval = .ok c ↔ c.toNat = a.toNat + b.toNat := by
  constructor
  · exact fun h => (Percolator.Reward.Proofs.Scalar.add_ok h).1
  · intro total
    have fit : a.toNat + b.toNat < 2 ^ 64 := by rw [← total]; exact c.toNat_lt
    change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b)
      else .error Err.arithmeticOverflow) = .ok c
    rw [ite_eq_left fit]
    exact congrArg Except.ok (UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit, total]))

private theorem subtracted {a b c : UInt64} :
    (Query.Scalar.sub a b).eval = .ok c ↔ c.toNat + b.toNat = a.toNat := by
  change (if b ≤ a then Except.ok (a - b) else .error Err.arithmeticOverflow) = .ok c ↔ _
  by_cases h : b ≤ a
  · rw [ite_eq_left h, Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ h]
    have := UInt64.le_iff_toNat_le.mp h
    omega
  · rw [ite_eq_right h]
    have := mt UInt64.le_iff_toNat_le.mpr h
    constructor
    · intro impossible
      cases impossible
    · intro eq
      omega

private theorem quote_iff (v : Close.View) (slot : UInt64) (r : Close.Result) :
    (Close.settle v slot v.limit (gt v.prices.yes v.prices.no) false).eval = .ok r ↔
    Quote v slot r := by
  have ended : (slot >= v.stop || (false && v.limit == 0)) = true ↔ slot ≥ v.stop := by simp
  simp only [Close.settle, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure,
    Query.Scalar.eval_ok_require, Query.exists_unit, added, subtracted, ended] <;> rfl

private theorem read_iff (d : Call) (s : PdaSigner (Fin count)) (v : Close.View) :
    (checks s d.c.slot).read.eval d.inputs = .ok v ↔ Observed d v := by
  change (do
    let a ← Close.readMarket decision terms config proposal escrow mint token
    Query.check (a.kind < 3) Close.bad
    pure a : Query (Fin count) 1 Close.View).eval d.inputs = .ok v ↔ _
  simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.exists_unit, decide_eq_true_eq]
  constructor
  · rintro ⟨a, read, kind, eq⟩
    cases eq
    exact ⟨read, kind⟩
  · rintro ⟨read, kind⟩
    exact ⟨v, read, kind, rfl⟩

theorem onlyIf : OnlyIf := by
  intro d ok
  let s := gate.signer d.inputs
  have long := d.signed_long (checks s) (authority := gate) (call := burnCall) (when_ := nonzero)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) Program.dispatch_eq (signedRow s) ok
    (unique := Program.unique)
  obtain ⟨⟨n, apart, specs, v, r, read, computed⟩, pda, _⟩ :=
    d.met_signed_routed (checks s) (authority := gate) (call := burnCall) (when_ := nonzero)
      (owned := rfl) (unsigned := fun _ _ _ => rfl) (Program.routes (signedRow s))
      (safe s _) (bounded s _) sized ok
  exact ⟨long, n, apart, pda, specs, v, r, (read_iff d s v).mp read, (quote_iff _ _ _).mp computed⟩

theorem works : Works := by
  rintro d ⟨long, n, apart, pda, specs, v, r, seen, money⟩ ⟨fits, tokenOK⟩
  let s := gate.signer d.inputs
  refine d.meets_signed_routed (checks s) (authority := gate) (call := burnCall) (when_ := nonzero)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (Program.routes (signedRow s))
    (safe s _) (bounded s _) sized ?_ long
    ⟨n, apart, specs, v, r, (read_iff d s v).mpr seen, (quote_iff _ _ _).mpr money⟩ fits pda ?_
  · intro p member
    change p ∈ [(decision, config), (decision, proposal), (config, proposal)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide
  · intro a b read computed positive
    exact tokenOK a b ((read_iff d s a).mp read) ((quote_iff _ _ _).mp computed)
      (by simpa [nonzero] using positive)

theorem promises : Promises := ⟨Finish.exactAccounts, onlyIf, works, Finish.effect⟩

#print axioms promises

end Percolator.Conditional.Proofs.GovernanceFinish
