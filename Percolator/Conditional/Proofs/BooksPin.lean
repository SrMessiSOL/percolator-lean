import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslPdaSignerRun
import LeanSVM.Verify.DslLedgerExt
import Percolator.Conditional.Program

/-! # A final check of an external PDA, without signing or making a call

The address check runs *after* the handler writes. The input to it may
have changed. Only the keys and the one record from which this check
reads seeds are needed. That record must be outside the written slots.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksPin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslLedgerExt

abbrev Op (n : Nat) := UInt64 → Handler 3 (Fin n) 1 Opening.View Opening.Plan

variable {n : Nat} {op : UInt8} (d : Attempt dispatch op n) (h : Op n) (check : PdaCheck (Fin n))

/-- The handler checks the address using only the unchanged anchor record
and public keys. No trust in the submitted address is needed. -/
structure Guarded (anchor : Fin n) : Prop where
  after : ∀ a b p, (h d.c.slot).after a d.c.slot b p = (check.run p >>= fun _ => Pure.pure ())
  away : ∀ i, (h d.c.slot).targets i ≠ anchor
  inside : (∀ p ∈ (h d.c.slot).specs, p.2.Sat d.inputs p.1) → check.bounded d.inputs
  stable : ∀ y : Inputs (Fin n), y.key = d.inputs.key → y.acct anchor = d.inputs.acct anchor →
    check.matchesPda y = check.matchesPda d.inputs

variable {anchor : Fin n}

private theorem run (guard : Guarded d h check anchor)
    (sat : ∀ p ∈ (h d.c.slot).specs, p.2.Sat d.inputs p.1)
    (b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length)
    (full : ∀ i, b.nonDup (prefixIndex n d.enough i) = true) {s : SvmState}
    (mem : MemStackOr b.sPre s
      (dirtyData b (slotsListN 3 fun i => prefixIndex n d.enough ((h d.c.slot).targets i))))
    (stack : s.stackSp = STACK_MEM_HI - 40) :
    ∃ t, check.run (trailingCursor b (prefixIndex n d.enough) n) s =
      (if check.matchesPda d.inputs then SvmStep.ok (check.bump (midInputs b (prefixIndex n d.enough) s)) t
       else .err check.err t) ∧ MemStackOr s t (fun _ => False) := by
  let idx := prefixIndex n d.enough
  let mid := midInputs b idx s
  have stable : check.matchesPda mid = check.matchesPda d.inputs := by
    refine guard.stable mid rfl ?_
    refine midAcct_unchanged_of_not_mem b mem (full anchor) ?_
    intro member
    obtain ⟨i, same⟩ := (mem_slotsListN_iff _ _).mp member
    exact guard.away i (prefixIndex_injective same)
  have good := guard.inside sat
  have inside : check.bounded mid :=
    check.toPdaSeeds.fits_congr (x := d.inputs) (y := mid)
      (fun i => midAcct_data_size b s (idx i)) rfl good
  have decodes := decodes_mid b idx full mem (s1 := s) (fun _ _ => rfl)
  have room : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [stack]
    decide
  have aligned : s.stackSp.toNat % 8 = 0 := by rw [stack]; decide
  have ptrs := check.gate.ptrsAbove_slots b idx full room.2 (Query.slotCursor b idx).rest _ good
  obtain ⟨t, result, frame, _⟩ := check.run_exec decodes inside room aligned ptrs
  rw [show check.matchesPda (midInputs b idx s) = _ from stable] at result
  exact ⟨t, result, frame⟩

private theorem committed (b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length)
    {dirty : List (Fin d.metas.length)} {s t : SvmState} (mem : MemStackOr b.sPre s (dirtyData b dirty))
    (frame : MemStackOr s t (fun _ => False)) (q : Pubkey) :
    (commitIx d.c d.metas d.sg t).accts q = (commitIx d.c d.metas d.sg s).accts q := by
  refine commitIx_agree d.fits ?_ ?_
  · intro j hj _ nd x lower _
    have lo := (serializeTx_slot_info d.c d.metas d.sg d.ix d.pid d.fits hj nd).1
    have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact frame x (fun dirty => dirty.elim (fun low => Nat.not_lt_of_le
      (Nat.le_trans hi (Nat.le_trans lo lower)) low) id)
  · intro j hj key nd
    rw [← key]
    exact len_after_writes b mem hj nd

variable (guard : Guarded d h check anchor)
  (route : Attempt.Routes dispatch op
    (CheckedDispatch.exactly n (Handler.entry h getClockSlot Err.invalidArgument) Err.invalidArgument))
  (safe : (h d.c.slot).toUpdateN.Safe) (bounded : (h d.c.slot).toUpdateN.Bounded)

include guard route safe bounded in
theorem did (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    d.Meets (h d.c.slot) ∧ check.matchesPda d.inputs = true ∧ d.calls = [] ∧
      ∀ v r, (h d.c.slot).read.eval d.inputs = .ok v →
        ((h d.c.slot).compute v d.c.slot).eval = .ok r →
        WroteBut d.c d.committed d.pid
          (List.ofFn fun i => (d.key ((h d.c.slot).targets i), ((h d.c.slot).fields i v d.c.slot r).words)) [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed route ok) fits
  obtain ⟨_, v, new, b, before, done, _, sat, read, computed, _, slots, mem, stack, _, silent,
    _, _, _, _, _, wrote, stepped, agree, slotKept, made⟩ := Handler.ran h safe bounded d.fits ran fits
  obtain ⟨t, checked, frame⟩ := run d h check guard sat b (fun i => (slots i).1) mem stack
  rw [guard.after] at stepped
  obtain ⟨bump, mid, checked', rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  cases rest
  have same := check.gate.quiet _ _ _ _ checked'
  cases pin : check.matchesPda d.inputs with
  | false =>
    rw [pin] at checked
    cases checked.symm.trans checked'
  | true =>
    rw [pin] at checked
    cases checked.symm.trans checked'
    refine ⟨d.met_routed h route safe bounded ok fits, rfl, made.trans (same.calls.trans silent),
      fun v' r' read' plan' => ?_⟩
    obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
    obtain rfl : new = r' := Except.ok.inj (computed.symm.trans plan')
    exact WroteBut.of_agree wrote (fun q _ => (agree q).trans (committed d b mem frame q)) slotKept

include guard route safe bounded in
theorem works (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (met : d.Meets (h d.c.slot))
    (pin : check.matchesPda d.inputs = true) (fits : n < 2 ^ 64 := by decide) : d.ok := by
  obtain ⟨count, distinct, sat, v, new, read, computed⟩ := met
  have unique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let dep : Deployment :=
    { progId := d.pid, entrypoint := Handler.entry h getClockSlot Err.invalidArgument, isOffCurve := fun _ => False,
      isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => True }
  let present : StrictInput.Prefix n d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
  have full : ∀ i, (canonical d.fits d.pid).nonDup (prefixIndex n d.enough i) = true :=
    fun j => present.full _ j.isLt
  have done := Handler.works h safe bounded (dupErr := Err.invalidArgument) dep
    (ms := d.metas) (sg := d.sg) (ix := d.ix) (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩)
    d.fits d.enough unique d.opcode.1 sat
    (fun p listed => d.apart_of_distinct count distinct (apart p listed)) read computed (by
      intro s state
      obtain ⟨t, checked, frame⟩ := run d h check guard sat _ full state.memory state.stack
      rw [pin] at checked
      have still := check.gate.quiet _ _ _ _ checked
      refine ⟨t, ?_, ?_⟩
      · rw [guard.after, CheckedDispatch.bind_ok checked]
        rfl
      · exact (Synced.of_data_writes
          ((state.memory.trans frame).weaken fun _ both => both.elim id False.elim)
          (still.calls.trans state.calls)).endAccepted)
  obtain ⟨_, _, _, post, _, _, _, result, -, -, -, -, -, accepted⟩ := done
  refine ⟨post, ?_, accepted⟩
  rw [d.at_start route, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  exact result

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksPin."

end Percolator.Conditional.Proofs.BooksPin
