import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.HandlerMeetsTransfer

/-!
# Sufficient conditions for TransferChecked behind an address check

An address check uses 144 more bytes of stack than a plain entry. Keep
that stack depth through the handler's stores, apply the SDK's forward
SPL theorem, then check the runtime's owner and length conditions.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyWorksTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslSplForward
open LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.Token2022Cpi

variable {entry : Ptr → SolanaM Unit} {op : UInt8} {k n : Nat} {len : UInt64} {α β : Type}
  (d : Attempt entry op n)

private theorem send (spl : SplTransferCall (Fin n) α β) {v : α} {r : β}
    (ok : Handler.CanSend spl d.inputs d.sg v r)
    (four : [spl.src, spl.mint, spl.dst, spl.authAcct].Nodup)
    (targets : Fin k → Fin n)
    (clean : ∀ i, targets i ≠ spl.src ∧ targets i ≠ spl.mint ∧ targets i ≠ spl.dst)
    {s : SvmState} (record : SameRecord d.start s) (sp : s.stackSp = STACK_MEM_HI - 184)
    (caller : s.callerProgramId = pubkeyToBytes d.pid) (handler : s.cpiHandler = d.cpi) :
    let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
    let idx := prefixIndex n d.enough
    (∀ j, b.nonDup (idx j) = true) →
    MemStackOr b.sPre s (dirtyData b (slotsListN k fun j => idx (targets j))) →
    ∃ t, spl.run v r (trailingCursor b idx n) s = .ok () t ∧ EndAccepted d.c d.metas d.sg d.pid t := by
  intro b idx full memory
  have inj : ∀ i j, idx i = idx j → i = j := fun _ _ same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have outside (i : Fin n) (free : ∀ j, targets j ≠ i) :
      idx i ∉ slotsListN k fun j => idx (targets j) := fun member => by
    obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact free j (inj _ _ same)
  have minimum : spl.auth.minStack + 1 ≤ s.stackSp.toNat := by
    rw [sp]
    have small : spl.auth.minStack ≤ 449 := by
      unfold SplAuthKind.minStack
      split <;> decide
    exact Nat.le_trans (Nat.succ_le_succ small) (by decide)
  have high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [sp]; decide
  have distinct : [idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct].Nodup := by
    have mapped : ([spl.src, spl.mint, spl.dst, spl.authAcct].map idx).Nodup :=
      List.Pairwise.map idx (fun i j ne same => ne (inj i j same)) four
    exact mapped
  have lens : s.callerSlots = b.sPre.callerSlots := record.dataLens
  have allocated : s.txDataAllocated = 0 := record.allocated
  obtain ⟨done, -, ran, -⟩ := splCall_run_fwd_v1_of_facts spl b idx (mid := s) (v := v) (res := r)
    (fun mem inv known => by
      rw [handler]
      exact d.policy.1 mem inv known)
    memory caller record.privileges lens (by rw [allocated]; decide) record.baseline
    (by rw [record.linked]; exact d.unlinked.1)
    minimum high full distinct (outside _ fun j => (clean j).1)
    (outside _ fun j => (clean j).2.2) (outside _ fun j => (clean j).2.1)
    ok.sourceWritable ok.destinationWritable ok.token ok.facts ok.authoritySize
    (by
      have signs := ok.signs
      cases auth : spl.auth with
      | signer _ => trivial
      | pda _ _ _ _ => rw [auth] at signs; exact signs)
    (by
      have signs := ok.signs
      cases auth : spl.auth with
      | signer _ => rw [auth] at signs; exact signs
      | pda _ _ _ _ => trivial)
  have synced : Synced d.c d.metas d.sg s := Synced.of_data_writes memory record.calls
  have slots : SlotsHeld b s := SlotsHeld.of_data_writes memory
  obtain ⟨_, one, _, _, wired⟩ := spl.recorded b idx full (Nat.le_of_succ_le minimum) high ran
  have kept : Synced d.c d.metas d.sg done ∧ SlotsHeld b done := by
    refine synced.of_wired slots wired one (fun a member => ?_) high lens (spl.lens_run ran)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, PassedCall.every_full (full _), rfl⟩
  exact ⟨done, ran, kept.1.endAccepted⟩

theorem works {check : PdaGate (Fin n)} {dupErr tooMany : UInt64}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β)
    {owned : check.seeds.prog = .program} (spl : SplTransferCall (Fin n) α β)
    (route : Attempt.Routes entry op (CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany))
    (safe : ∀ s, (h s d.c.slot).toUpdateN.Safe) (bound : ∀ s, (h s d.c.slot).toUpdateN.Bounded)
    (declared : ∀ s v r p, (h s d.c.slot).after v d.c.slot r p = spl.run v r p)
    (apart : ∀ s, ∀ p ∈ (h s d.c.slot).distinct, p.1 ≠ p.2)
    (four : [spl.src, spl.mint, spl.dst, spl.authAcct].Nodup)
    (clean : ∀ s i, (h s d.c.slot).targets i ≠ spl.src ∧ (h s d.c.slot).targets i ≠ spl.mint ∧
      (h s d.c.slot).targets i ≠ spl.dst)
    (long : len.toNat ≤ d.ix.size) (bounded : check.bounded d.inputs)
    (accepted : check.matchesPda d.inputs = true) (fits : n < 2 ^ 64 := by decide) :
    let g := h (check.signer d.inputs) d.c.slot
    d.Meets g →
    (∀ v r, g.read.eval d.inputs = .ok v → (g.compute v d.c.slot).eval = .ok r →
      Handler.CanSend spl d.inputs d.sg v r) → d.ok := by
  intro g met can
  obtain ⟨count, distinct, sat, v, r, read, computed⟩ := met
  have unique : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let S : StrictInput.Prefix n d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
  let b : TxSlotBundle d.c d.metas d.sg d.ix d.pid d.metas.length := canonical d.fits d.pid
  let idx := prefixIndex n d.enough
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have same : d.start.mem = b.sPre.mem := rfl
  have stack : d.start.stackSp = STACK_MEM_HI := rfl
  have valid : ValidSerializedInput d.start ACC_MEM_LO b.specs (UInt64.ofNat d.ix.size) := by
    have val := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds d.c d.metas d.sg d.ix d.pid d.fits)
    rwa [TxSlotBundle.specs]
  have plain : MemStackOr b.sPre d.start (fun _ => False) := fun a _ => congrFun same a
  have decodes : Query.Decodes 0 d.inputs (trailingCursor b idx n) d.start :=
    decodeTrailing b idx full plain (Nat.zero_le _) n d.enough
  have hi : d.start.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨s1, checked, frame1, meta1, sp1, -⟩ := check.exec decodes bounded (by rw [stack]; decide)
    (by rw [stack]; decide) (check.ptrsAbove_slots b idx full hi _ _ bounded)
  rw [accepted] at checked
  rw [stack] at sp1
  have record := check.quiet _ _ _ _ checked
  obtain ⟨slot, w, clock, now, -⟩ := fwd_getClockSlot s1 (by unfold MathSpecs.StackRoom; rw [sp1]; decide)
    (by rw [sp1]; decide)
  obtain rfl : slot = d.c.slot := now.trans meta1.1
  have shape := getClockSlot_frame clock.run
  have fresh : MemStackOr b.sPre w (fun _ => False) := fun a ha =>
    (clock.mem a ha).trans ((frame1 a ha).trans (plain a ha))
  obtain ⟨before, only, memory, _, _, _, finish⟩ := Handler.run_from g (safe _) (bound _) d.fits d.enough
    full long sat (fun p listed => d.apart_of_distinct count distinct (apart _ p listed)) read computed fresh
  have still : SameRecord d.start before := by
    rw [only, shape]
    exact record.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sp : before.stackSp = STACK_MEM_HI - 184 := by
    rw [only, shape]
    change s1.stackSp - 40 = _
    rw [sp1]
    decide
  have caller : before.callerProgramId = pubkeyToBytes d.pid := by rw [only, shape]; exact meta1.2.2.2.2.1
  have policy : before.cpiHandler = d.cpi := by rw [only, shape]; exact meta1.2.2.2.2.2
  obtain ⟨t, ran, endOk⟩ := send d spl (can v r read computed) four g.targets
    (clean (check.signer d.inputs)) still sp caller policy full memory
  have stepped : g.after v d.c.slot r (trailingCursor b idx n) before = .ok () t := by
    unfold g
    rw [declared]
    exact ran
  obtain ⟨last, ran_, _, _, _, onlyLogs⟩ := finish t stepped
  refine ⟨last, ?_, onlyLogs ▸ endOk⟩
  rw [d.at_start route, CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold Handler.entryPda
  rw [withPrefixTrailing_run n dupErr _ b valid d.enough full]
  unfold runWithSigner runWithPda
  exact (CheckedDispatch.bind_ok checked).trans ((CheckedDispatch.bind_ok clock.run).trans ran_)

end Percolator.Conditional.Proofs.CustodyWorksTransfer
