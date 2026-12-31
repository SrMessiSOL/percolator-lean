import Percolator.Conditional.Audit.Collect
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs
import Percolator.Reward.Proofs.ScalarFacts

/-! An idle Reward collects into rollover, without creating an epoch. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
namespace Percolator.Conditional.Proofs.Collect
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt
open Percolator.Reward.Handlers Percolator.Conditional.Audit.Collect
open Percolator.Reward.Proofs.StartEpoch (claim_sized checked)

private abbrev checks (s : PdaSigner (Fin 10)) (t : UInt64) :=
  (Funding.collectHandler s t).toVerifiedHandlerN

private def always (_ : StartRead) (_ : UInt64) (_ : StartPlan) := true

private theorem row (s : PdaSigner (Fin 10)) :
    ((5 : UInt8), exactly 10 (Handler.signedEntry gate (checks s) claimCall always Err.invalidArgument)
      Err.invalidArgument) ∈ Percolator.Conditional.rows := by
  have h : collect = exactly 10 (Handler.entryPda gate Funding.collectHandler Err.invalidArgument)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  have j : Handler.entryPda gate Funding.collectHandler Err.invalidArgument =
      Handler.signedEntry gate (checks s) claimCall always Err.invalidArgument := rfl
  rw [← j, ← h]
  simp [Percolator.Conditional.rows]

private theorem safe (s : PdaSigner (Fin 10)) (t : UInt64) : (checks s t).toUpdateN.Safe := by
  refine (checks s t).safe
    (tSpecs := fun _ =>
      { writable := true, owner := .program, minSize := Percolator.Reward.Rec.Reward.size,
        exactSize := some Percolator.Reward.Rec.Reward.size,
        tag := some (0, Percolator.Reward.MAGIC_REWARD), errTag := Percolator.PErr.invalidMagic })
    (fun i j ne => (ne (Subsingleton.elim i j)).elim)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  dsl_words

private theorem read_iff (d : Call) (s : PdaSigner (Fin 10)) (v : StartRead) :
    (checks s d.c.slot).read.eval d.inputs = .ok v ↔ d.ix.size = 1 ∧ startRead.eval d.inputs = .ok v := by
  change (do
    Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
    startRead : Query (Fin 10) 1 StartRead).eval d.inputs = .ok v ↔ _
  rw [← d.ix_size_iff 1 (by decide)]
  query_ok []
  <;> rfl

private theorem computed (s : PdaSigner (Fin 10)) (t : UInt64) (v : StartRead) (r : StartPlan) :
    ((checks s t).compute v t).eval = .ok r ↔
      0 < v.claim ∧ ∃ free : UInt64, free.toNat = v.rollover.toNat + v.claim.toNat ∧
        (⟨0, free, 0, 0, 0⟩ : StartPlan) = r := by
  change (do
    Query.Scalar.require (v.claim > 0) Err.invalidArgument
    let free ← Query.Scalar.add v.rollover v.claim
    return ⟨0, free, 0, 0, 0⟩ : Query.Scalar StartPlan).eval = .ok r ↔ _
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.Scalar.eval_ok_require,
    Query.exists_unit, decide_eq_true_eq]
  constructor
  · rintro ⟨positive, free, add, eq⟩
    exact ⟨positive, free, (Percolator.Reward.Proofs.Scalar.add_ok add).1, eq⟩
  · rintro ⟨positive, free, sum, eq⟩
    have small : v.rollover.toNat + v.claim.toNat < 2^64 := by rw [← sum]; exact free.toNat_lt
    refine ⟨positive, free, ?_, eq⟩
    change (if v.rollover.toNat + v.claim.toNat < 2^64 then Except.ok (v.rollover + v.claim)
      else .error Err.arithmeticOverflow) = .ok free
    rw [ite_eq_left small]
    exact congrArg Except.ok (UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt small, sum]))

private theorem met (d : Call) (ok : d.ok) :
    Allowed d ∧ ∃ (v : StartRead) (r : StartPlan), startRead.eval d.inputs = .ok v ∧
    0 < v.claim ∧ r.rest.toNat = v.rollover.toNat + v.claim.toNat ∧
    d.CallMade { (Funding.collectHandler (gate.signer d.inputs) d.c.slot).toVerifiedHandlerN with } claimCall always v r := by
  let s := gate.signer d.inputs
  obtain ⟨⟨n, distinct, specs, v, r, read, result⟩, pda, did⟩ :=
    d.met_signed_routed (checks s) (authority := gate) (call := claimCall) (when_ := always)
      (owned := rfl) (unsigned := fun _ _ _ => rfl) (Program.routes (row s))
      (safe s _) (Reads.collectBounded s _) claim_sized ok
  obtain ⟨size, seen⟩ := (read_iff d s v).mp read
  obtain ⟨positive, free, total, rfl⟩ := (computed s _ _ _).mp result
  exact ⟨⟨n, distinct, pda, specs, size, v, seen, positive, total ▸ free.toNat_lt⟩,
    v, ⟨0, free, 0, 0, 0⟩, seen, positive, total, (did _ _ read result).1⟩

theorem onlyIf : OnlyIf := by
  refine ⟨?_, fun d ok => (met d ok).1⟩
  have plain : ((5 : UInt8), exactly 10 (Handler.entryPda gate Funding.collectHandler Err.invalidArgument)
      Err.invalidArgument) ∈ Percolator.Conditional.rows := by
    have equal : collect = exactly 10 (Handler.entryPda gate Funding.collectHandler Err.invalidArgument)
        Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
    rw [← equal]
    simp [Percolator.Conditional.rows]
  exact Attempt.exactlyOf (inner := Handler.entryPda gate Funding.collectHandler Err.invalidArgument)
    (tooMany := Err.invalidArgument) fun d ok => d.ran_routed (Program.routes plain) ok

theorem works : Works := by
  rintro d ⟨n, distinct, pda, specs, size, v, seen, positive, small⟩ ⟨bounded, inside, accepts⟩
  let s := gate.signer d.inputs
  let r : StartPlan := ⟨0, v.rollover + v.claim, 0, 0, 0⟩
  refine d.meets_signed_routed (checks s) (authority := gate) (call := claimCall) (when_ := always)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (Program.routes (row s))
    (safe s _) (Reads.collectBounded s _) claim_sized ?_ d.opcode.1
    ⟨n, distinct, specs, v, r, (read_iff d s v).mpr ⟨size, seen⟩, (computed s _ _ _).mpr
      ⟨positive, v.rollover + v.claim, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt small], rfl⟩⟩ bounded pda ?_
    (inside := inside)
  · intro p member
    change p ∈ [(Start.config, Start.epoch)] at member
    rw [List.mem_singleton] at member
    subst p
    decide
  · intro a b read result _
    exact accepts a b ((read_iff d s a).mp read).2 result

theorem effect : Effect := by
  intro d ok
  obtain ⟨_, v, r, seen, positive, sum, call⟩ := met d ok
  have small : (d.c.acctOrEmpty (d.key Start.market)).data.size < 2 ^ 64 := by
    have h := d.fits.2.1 (d.metas[Start.market.val]'(Nat.lt_of_lt_of_le Start.market.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have facts := checked seen small
  refine ⟨v, r, seen, positive, ?_, facts.active, sum, call, call.wrote⟩
  have amount := facts.claim
  split at amount
  · exact amount
  · rw [amount] at positive
    exact absurd positive (by decide)

end Percolator.Conditional.Proofs.Collect
