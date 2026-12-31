import Percolator.Conditional.Audit.GovernanceVeto
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.Proofs.Veto
import Percolator.Conditional.ReadProofs

/-! # From the dispatched instruction to the two optional CPI stages -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceVeto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.GovernanceModule (SET_RATE SET_WEIGHT)

theorem row : ((22 : UInt8), exactly count
    (Handler.entryPda gate Challenge.finish Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : finishVeto = exactly count
      (Handler.entryPda gate Challenge.finish Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

theorem safe (sig : PdaSigner (Fin count)) (t : UInt64) :
    (Challenge.finish sig t).toUpdateN.Safe := by
  dsl_safe Challenge.finish sig t

private def firstStage (sig : PdaSigner (Fin count)) (s : Challenge.State)
    (slot : UInt64) (r : Close.Result) (p : Cursor (Fin count)) : SolanaM Unit :=
  if r.burn != 0 then burnCall.toAfterSigned sig s slot r p else pure ()

private def lastStage (s : Challenge.State) (slot : UInt64) (r : Close.Result)
    (p : Cursor (Fin count)) : SolanaM Unit :=
  if Challenge.deliver r.outcome s.clock.scheduled then
    if s.action == SET_RATE then (Challenge.revoke 8).toAfter s slot r p
    else if s.action == SET_WEIGHT then (Challenge.revoke 10).toAfter s slot r p
    else (Challenge.revoke 11).toAfter s slot r p
  else pure ()

theorem stages (sig : PdaSigner (Fin count)) (s : Challenge.State)
    (slot : UInt64) (r : Close.Result) (p : Cursor (Fin count)) (before done : SvmState)
    (step : (Challenge.finish sig slot).after s slot r p before = .ok () done) :
    ∃ mid : SvmState,
      (if r.burn != 0 then burnCall.toAfterSigned sig s slot r p before = .ok () mid
       else before = mid) ∧
      (if Challenge.deliver r.outcome s.clock.scheduled then
        (Challenge.revoke (opcode s)).toAfter s slot r p mid = .ok () done
       else mid = done) := by
  have seq : (Challenge.finish sig slot).after s slot r p =
      (firstStage sig s slot r p >>= fun _ => lastStage s slot r p) := by
    cases paid : (r.burn != 0) <;>
      simp only [Challenge.finish, firstStage, lastStage, paid, Bool.false_eq_true, ↓reduceIte] <;> rfl
  rw [seq] at step
  obtain ⟨⟨⟩, mid, one, two⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp step
  refine ⟨mid, ?_, ?_⟩
  · unfold firstStage at one
    split at one
    · next paid => rw [ite_eq_left paid]; exact one
    · next free => rw [ite_eq_right free]; cases one; rfl
  · unfold lastStage at two
    split at two
    · next deliver =>
      rw [ite_eq_left deliver]
      unfold opcode
      split at two
      · next rate => rw [ite_eq_left rate]; exact two
      · next notRate =>
        rw [ite_eq_right notRate]
        split at two
        · next weight => rw [ite_eq_left weight]; exact two
        · next addition => rw [ite_eq_right addition]; exact two
    · next skip => rw [ite_eq_right skip]; cases two; rfl

private theorem quiet (d : Call) (s : Challenge.State) (r : Close.Result)
    (delivered : Delivered d s r) (slot : d.committed.slot = d.c.slot) : Quiet d s r := by
  rintro zero skip
  obtain ⟨_, before, mid, done, _, silent, wrote, burn, cancel, agree, calls⟩ := delivered
  have same : before = mid := by simpa [zero] using burn
  have last : mid = done := by simpa [skip] using cancel
  subst mid done
  exact ⟨calls.trans silent, WroteBut.of_agree wrote (fun q _ => agree q) slot⟩

theorem effect : Effect := by
  intro d ok
  obtain ⟨⟨_, apart, _⟩, _⟩ := d.met_pda_routed Challenge.finish (Program.routes row)
    (fun sig => safe sig _) (fun sig => Reads.finishVetoBounded sig _) ok
  obtain ⟨n, st, post, own, same, stack, now, _, none, _, _, _, _, _, _, run, committed, made⟩ :=
    d.ran_with_routed (Program.routes row) ok
  obtain ⟨_, s, r, b, before, done, _, _, pda, specs, read, computed, _, _, _, _, _, _, silent,
      handler, _, _, _, _, _, wrote, step, agree, called, _⟩ :=
    Handler.ran_pda_from Challenge.finish (fun sig => safe sig _)
      (fun sig => Reads.finishVetoBounded sig _) d.fits same stack now none run (by decide)
  let sig := gate.signer d.inputs
  have seen : Observed d s r := ⟨n, apart, pda, specs, read, computed⟩
  have plan : (Close.settle s.market d.c.slot s.clock.slotLimit (Challenge.wins s) true).eval = .ok r :=
    computed
  have funds := ReserveProofs.accounted plan
  have verdict : Verdict s d.c.slot r :=
    ⟨funds.within, funds.balanced, fun grid => Veto.decision sig s d.c.slot r grid computed⟩
  obtain ⟨mid, first, last⟩ := stages sig s d.c.slot r
    (trailingCursor b (prefixIndex count d.enough) count) before done step
  have delivered : Delivered d s r := by
    refine ⟨b, before, mid, done, handler.trans own, silent, wrote, first, last, ?_, made.symm.trans called⟩
    intro q
    rw [committed]
    exact agree q
  exact ⟨s, r, seen, verdict, delivered, quiet d s r delivered (by rw [committed]; rfl)⟩

theorem onlyIf : OnlyIf := by
  refine ⟨Attempt.exactlyOf (inner := Handler.entryPda gate Challenge.finish Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed (Program.routes row) ok), ?_⟩
  intro d ok
  obtain ⟨s, r, seen, verdict, _⟩ := effect d ok
  obtain ⟨_, ran⟩ := d.ran_with_routed (Program.routes row) ok
  exact ⟨Handler.entryPda_long d.fits ran.ranCalling (by decide), s, r, seen, verdict⟩

theorem promises : Promises := ⟨onlyIf, effect⟩

#print axioms promises

end Percolator.Conditional.Proofs.GovernanceVeto
