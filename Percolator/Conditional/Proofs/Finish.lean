import Percolator.Conditional.Audit.Finish
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs
import Percolator.Conditional.ReserveProofs
import Percolator.Conditional.MathProofs
import LeanSVM.Verify.TransactionHandlerAccepted

/-! From a successful call of the real table to the quote accounting,
    the single optional SPL instruction and its effect on both accounts. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2048

namespace Percolator.Conditional.Proofs.Finish
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Conditional.Close.Finish Percolator.Conditional.Audit.Finish

private abbrev gate := Close.auth.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff

private abbrev burnCall :=
  Close.burnSpec (V := Close.View) escrow mint authority token Close.Result.burn

private def nonzero (_ : Close.View) (_ : UInt64) (r : Close.Result) : Bool := r.burn != 0

private abbrev checks (s : PdaSigner (Fin count)) (now : UInt64) :=
  (Close.handler s now).toVerifiedHandlerN

/-- The signer only affects the after-hook. The signed entry supplies the
    signer of the actual address check to the CPI. -/
private theorem asSigned (s : PdaSigner (Fin count)) :
    Handler.entryPda gate Close.handler Err.invalidArgument =
      Handler.signedEntry gate (checks s) burnCall nonzero Err.invalidArgument := rfl

private theorem row : ((19 : UInt8), exactly count
    (Handler.entryPda gate Close.handler Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : finishDecision = exactly count
      (Handler.entryPda gate Close.handler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem exactAccounts : Exactly :=
  Attempt.exactlyOf (inner := Handler.entryPda gate Close.handler Err.invalidArgument) (tooMany := Err.invalidArgument)
    fun d ok => d.ran_routed (Program.routes row) ok

private theorem different (d : Call) (ok : d.ok) : d.Distinct := by
  obtain ⟨n, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Program.routes row) ok) (by decide)
  obtain ⟨_, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := ran
  unfold Handler.entryPda at run
  obtain ⟨_, parsed⟩ := HandlerContract.StrictInput.Prefix.of_ok Err.invalidArgument d.fits same
    (by decide : count < 2 ^ 64) run
  have u := parsed.unique
  rwa [List.take_of_length_le (Nat.le_of_eq n)] at u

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

private theorem amounts {v : Close.View} {r : Close.Result} {slot : UInt64}
    (ok : (Close.settle v slot v.limit (gt v.prices.yes v.prices.no) false).eval = .ok r) :
    Amounts slot v r := by
  have a := ReserveProofs.accounted ok
  simp only [Close.settle, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure,
    Query.Scalar.eval_ok_require, Query.exists_unit] at ok
  have ended : slot ≥ v.stop := by simpa using ok.1
  have ready : (cancelled v slot || v.combined == v.batches) = true := ok.2.1
  have selected (yes no : UInt64) :
      Depth.pick (gt v.prices.yes v.prices.no) yes no =
        if total v.prices.no < total v.prices.yes then yes else no := by
    unfold Depth.pick
    by_cases win : total v.prices.no < total v.prices.yes
    · have h : gt v.prices.yes v.prices.no = true := (gt_iff _ _).mpr win
      rw [ite_eq_left h, ite_eq_left win]
    · have h : gt v.prices.yes v.prices.no ≠ true := fun eq => win ((gt_iff _ _).mp eq)
      rw [ite_eq_right h, ite_eq_right win]
  refine ⟨ended, fun active => ?_, ?_, ?_, ?_, ?_, a.within, a.balanced⟩
  · simpa [active] using ready
  · rw [a.outcome, selected] <;> rfl
  · rw [a.spend, selected] <;> rfl
  · rw [a.burn, selected] <;> rfl
  · simpa [Depth.pick] using a.hold

private theorem notWritten (d : Call) (v : Close.View) (r : Close.Result)
    (n : d.metas.length = count) (distinct : d.Distinct)
    (i : Fin count) (a : i ≠ decision) (b : i ≠ config) (c : i ≠ proposal) :
    d.key i ∉ (changes d v r).map Prod.fst := by
  simp only [changes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨d.apart_of_distinct n distinct a, d.apart_of_distinct n distinct b, d.apart_of_distinct n distinct c⟩

private theorem destroyed (d : Call) (v : Close.View) (r : Close.Result)
    (n : d.metas.length = count) (distinct : d.Distinct)
    (took : AcceptedCall d.cpi splTokenProgId (SplBurn.data r.burn)
      (SplBurn.accounts (d.key escrow) (d.key mint) (d.key authority)) d.pid (changes d v r) d.c d.committed) :
    (d.committed.acctOrEmpty (d.key escrow)).splAmount.toNat + r.burn.toNat =
      (d.c.acctOrEmpty (d.key escrow)).splAmount.toNat ∧
    (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
      (d.c.acctOrEmpty (d.key mint)).splSupply.toNat := by
  obtain ⟨mid, mem, inv, mem', wrote, presents, accepted, answered⟩ := took
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, shown⟩ := SplBurn.shown presents
    rw [shown.op]
    decide
  rw [d.policy.token_call presents.program op] at accepted
  have burned := SplBurn.burned presents (d.apart_of_distinct n distinct (by decide))
    (d.apart_of_distinct n distinct (by decide)) accepted answered
  have src := wrote.others _ (notWritten d v r n distinct escrow (by decide) (by decide) (by decide))
  have coin := wrote.others _ (notWritten d v r n distinct mint (by decide) (by decide) (by decide))
  rw [← src, ← coin]
  exact ⟨burned.left, burned.supply⟩

theorem effect : Effect := by
  intro d ok
  have route := Program.routes row
  obtain ⟨n, ran⟩ := d.ran_with_routed route ok
  have distinct := different d ok
  let signer := gate.signer d.inputs
  rw [asSigned signer] at ran
  obtain ⟨_, v, r, _, pda, _, read, computed, _, calls, _, wrote, target, accepted⟩ :=
    Handler.accepted_signed (authority := gate) (checks signer) (call := burnCall) (when_ := nonzero)
      (dupErr := Err.invalidArgument) (owned := rfl) (unsigned := fun _ _ _ => rfl)
      (safe signer _) (bounded signer _) sized d.fits ran
  have seen : (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
      v.kind < 3 := by
    change (do
      let a ← Close.readMarket decision terms config proposal escrow mint token
      Query.check (a.kind < 3) Close.bad
      pure a : Query (Fin count) 1 Close.View).eval d.inputs = .ok v at read
    simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.exists_unit, decide_eq_true_eq] at read
    obtain ⟨a, ha, kind, eq⟩ := read
    cases eq
    exact ⟨ha, kind⟩
  refine ⟨distinct, pda, v, r, seen.1, seen.2, amounts computed, computed, ?_⟩
  by_cases yes : nonzero v d.c.slot r = true
  · rw [ite_eq_left yes] at calls wrote
    have prog := target yes splTokenProgId rfl
    have took := accepted yes
    rw [prog] at took
    have pair := destroyed d v r n distinct took
    obtain ⟨made, single, shape⟩ := calls
    rw [prog] at shape
    change (r.burn != 0) = true at yes
    rw [ite_eq_left yes]
    refine ⟨wrote, ?_, pair.1, pair.2⟩
    rw [ite_eq_left yes]
    exact ⟨made, single, shape⟩
  · rw [ite_eq_right yes] at calls wrote
    change ¬ (r.burn != 0) = true at yes
    have zero : r.burn = 0 := by simpa using yes
    rw [ite_eq_right yes]
    have unchanged : WroteBut d.c d.committed d.pid (changes d v r) [] := wrote
    have src := unchanged.others _ (notWritten d v r n distinct escrow (by decide) (by decide) (by decide))
      (List.not_mem_nil)
    have coin := unchanged.others _ (notWritten d v r n distinct mint (by decide) (by decide) (by decide))
      (List.not_mem_nil)
    refine ⟨unchanged, ?_, ?_, ?_⟩
    · rw [ite_eq_right yes]
      exact calls
    · rw [src, zero]
      rfl
    · rw [coin, zero]
      rfl

#print axioms exactAccounts
#print axioms effect

end Percolator.Conditional.Proofs.Finish
