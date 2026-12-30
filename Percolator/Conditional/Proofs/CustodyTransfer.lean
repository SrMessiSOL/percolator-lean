import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.HandlerMeetsTransfer

/-!
# TransferChecked after an address check

The SDK proves `ran_transfer` for a plain entry. A checked signer changes
the stack depth before the CPI. Use the SDK's `ran_pda` at that depth
and the same SPL accounting and call-record lemmas as `ran_transfer`.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace Percolator.Conditional.Proofs.CustodyTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite

private theorem onAccounts {c c' c'' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (same : ∀ q, c'.accts q = c''.accts q) (moved : Transferred c c'' mint src dst auth amount) :
    Transferred c c' mint src dst auth amount := by
  have eq (q : Pubkey) : c'.acctOrEmpty q = c''.acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [same q]
  exact ⟨moved.source, moved.destination, moved.allowed, eq src ▸ moved.left, eq dst ▸ moved.arrived,
    eq src ▸ moved.sourceBytes, eq src ▸ moved.sourceByOwner, eq dst ▸ moved.destinationBytes,
    eq src ▸ eq dst ▸ moved.wrapped, eq dst ▸ moved.unwrapped⟩

theorem sent {entry : Ptr → SolanaM Unit} {op : UInt8} {k n : Nat} {len : UInt64} {α β : Type}
    (d : Attempt entry op n) {check : PdaGate (Fin n)} {dupErr tooMany : UInt64}
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β)
    {owned : check.seeds.prog = .program} (spl : SplTransferCall (Fin n) α β)
    (route : Attempt.Routes entry op (CheckedDispatch.exactly n (Handler.entryPda check h dupErr owned) tooMany))
    (safe : ∀ s, (h s d.c.slot).toUpdateN.Safe) (bound : ∀ s, (h s d.c.slot).toUpdateN.Bounded)
    (declared : ∀ s v r p, (h s d.c.slot).after v d.c.slot r p = spl.run v r p)
    (classic : spl.programs = .classic) (distinct : spl.src ≠ spl.dst)
    (clean : ∀ s i, (h s d.c.slot).targets i ≠ spl.src ∧ (h s d.c.slot).targets i ≠ spl.dst)
    (ok : d.ok) (fits : n < 2 ^ 64 := by decide) :
    let g := h (check.signer d.inputs) d.c.slot
    d.metas.length = n ∧ d.Distinct ∧ check.matchesPda d.inputs = true ∧
    (∀ p ∈ g.specs, p.2.Sat d.inputs p.1) ∧ ∃ v r, d.Sent g spl v r := by
  obtain ⟨size, ran⟩ := RanCalling.exactly d.fits (d.ran_routed route ok) fits
  have long := Handler.entryPda_long d.fits ran fits
  obtain ⟨count, v, r, b, before, done, _, pda, sat, read, computed, _, at_, memory, low, _, _, silent,
    policy, _, caller, privileges, lens, _, wrote, stepped, agree, slotKept, made, _⟩ :=
    Handler.ran_pda h safe bound d.fits ran fits
  let idx := prefixIndex n count
  let x := trailingInputs d.c d.metas d.sg d.ix d.pid idx n
  have full : ∀ i, b.nonDup (idx i) = true := fun i => (at_ i).1
  have keys : ∀ i, b.key (idx i) = (trailingInputs d.c d.metas d.sg d.ix d.pid idx n).key i :=
    fun i => (at_ i).2
  have inj : ∀ i j, idx i = idx j → i = j := fun _ _ same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have separate : d.Distinct := d.distinct_of_apart size fun i j ne same =>
    ne (inj i j (Fin.ext (txAccSpecs_nonDup_unique d.c d.metas d.sg (idx i).isLt (idx j).isLt
      (b.hNonDup _ (full i)) (b.hNonDup _ (full j)) same)))
  rw [declared] at stepped
  have run : spl.run v r (Query.slotCursor b idx) before = .ok () done := stepped
  have minimum : spl.auth.minStack ≤ 449 := by
    unfold SplAuthKind.minStack
    split <;> decide
  have enough : spl.auth.minStack ≤ before.stackSp.toNat := by
    rw [low]
    exact Nat.le_trans minimum (by decide)
  have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    decide
  let g := h (check.signer x) d.c.slot
  have outside (i : Fin n) (free : ∀ j, g.targets j ≠ i) :
      idx i ∉ slotsListN k fun j => idx (g.targets j) := fun member => by
    obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact free j (inj _ _ same)
  obtain ⟨allows, token⟩ := spl.transferred b idx full policy memory enough high caller privileges lens
    (outside _ fun j => (clean _ j).1) (outside _ fun j => (clean _ j).2)
    (fun same => distinct (inj _ _ same)) run (final := done) (fun _ _ => rfl)
  obtain ⟨call, grown, is, -⟩ := spl.recorded b idx full enough high run
  have header (i : Fin n) : accKey before (b.slotPtr (idx i).val) =
      (trailingInputs d.c d.metas d.sg d.ix d.pid idx n).key i :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1.trans (keys i)
  simp only [keys] at allows token
  simp only [header] at is
  rw [classic] at allows
  have target : x.key spl.tokProg = splTokenProgId := eq_of_beq allows
  obtain ⟨auth, moved, rest⟩ := token target
  refine ⟨size, separate, pda, sat, v, r, long, read, computed, target, ⟨call, ?_, ?_⟩, auth,
    onAccounts agree moved, WroteBut.of_agree wrote (fun q free => ?_) slotKept⟩
  · rw [made, grown, silent]
    rfl
  · exact target ▸ is
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
    exact (agree q).trans (rest q free.1 free.2)

end Percolator.Conditional.Proofs.CustodyTransfer
