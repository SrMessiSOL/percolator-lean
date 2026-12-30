import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Verify.FutarchyRewardFrames

/-!
# Reusing the exchange cursor after a signed claim

A nested call may write account data, lamports and owners. Recover the
length bytes from the committed result. Keep the original key bytes and
slot addresses for the next call, including the realloc padding.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.LiveFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerCpiWriteback

set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {s t : SvmState} {b : TxSlotBundle c ms sg ix pid ms.length}
  {dirty : List (Fin ms.length)}

abbrev Written (b : TxSlotBundle c ms sg ix pid ms.length) (dirty : List (Fin ms.length)) (x : Ptr) :=
  dirtyData b dirty x ∨ ∃ i ∈ dirty, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 40 x

theorem clean (memory : MemStackOr b.sPre s (Written b dirty))
    (all : ∀ i, b.nonDup i = true) (i : Fin ms.length) (x : Ptr)
    (lo : (b.slotPtr i.val).toNat ≤ x.toNat)
    (hi : x.toNat < (b.slotPtr i.val).toNat + 40 ∨
      (b.slotPtr i.val).toNat + 80 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88) :
    s.mem x = b.sPre.mem x := by
  have at_ := b.slot_info (all i)
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  apply memory x
  rintro (sp | data | ⟨j, _, hit⟩)
  · have := at_.1
    omega
  · obtain ⟨j, _, _, hit⟩ := data
    have wide := (b.slot_info (all j)).2.1
    have base : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    unfold inSpanNat at hit
    by_cases eq : j = i
    · subst j; omega
    have sep := slotDisjoint eq (all j) (all i)
    unfold SlotDisjoint at sep
    omega
  · have wide := (b.slot_info (all j)).2.1
    have base := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have forty : (40 : UInt64).toNat = 40 := rfl
    unfold inSpan at hit
    by_cases eq : j = i
    · subst j; omega
    have sep := slotDisjoint eq (all j) (all i)
    unfold SlotDisjoint at sep
    omega

theorem lengths (memory : MemStackOr b.sPre s (Written b dirty))
    (all : ∀ i, b.nonDup i = true) (i : Fin ms.length) :
    s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have wide := (b.slot_info (all i)).2.1
  have size : ABI.accDataLenOffset.toNat = 80 := rfl
  have off := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  refine (readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) ?_).trans
    (b.slot_hdr_info_of_unchanged (all i) (fun _ _ => rfl)).2.2.1
  intro x hit
  unfold inSpan at hit
  have eight : (8 : UInt64).toNat = 8 := rfl
  exact clean memory all i x (by omega) (.inr (by omega))

private theorem named (memory : MemStackOr b.sPre s (Written b dirty))
    (all : ∀ i, b.nonDup i = true) (i : Fin ms.length) :
    accKey s (b.slotPtr i.val) = b.key i := by
  have wide := (b.slot_info (all i)).2.1
  have off := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  unfold accKey
  refine (readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) ?_).trans
    (b.slot_hdr_info_of_unchanged (all i) (fun _ _ => rfl)).1
  intro x hit
  unfold inSpan at hit
  have word : (32 : UInt64).toNat = 32 := rfl
  exact clean memory all i x (by omega) (.inl (by omega))

private theorem lengthByte (frame : RewardFrame c (commitIx c ms sg t))
    {i : Fin ms.length} (full : b.nonDup i = true) (wr : metaIsWritable ms (b.key i) = true)
    (x : Ptr) (lo : (b.slotPtr i.val).toNat + 80 ≤ x.toNat)
    (hi : x.toNat < (b.slotPtr i.val).toNat + 88) : t.mem x = b.sPre.mem x := by
  let p := b.slotPtr i.val + ABI.accDataLenOffset
  have eq := (frame (b.key i)).1
  rw [commit_slot b full wr, readChainAcctFromSlot_size] at eq
  have word : memReadU64 t.mem p = memReadU64 b.sPre.mem p := by
    change t.readU64 p = b.sPre.readU64 p
    rw [show b.sPre.readU64 p = _ from
      (b.slot_hdr_info_of_unchanged full (fun _ _ => rfl)).2.2.1]
    exact UInt64.toNat_inj.mp (eq.trans (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
      rfl))
  have wide := (b.slot_info full).2.1
  have size : ABI.accDataLenOffset.toNat = 80 := rfl
  have off : p.toNat = (b.slotPtr i.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have lt : x.toNat - p.toNat < 8 := by omega
  have same : p + UInt64.ofNat (x.toNat - p.toNat) = x := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simpa only [same] using byte_eq_of_memReadU64_eq word lt

theorem advance {ι : Type} {idx : ι → Fin ms.length}
    {target : TargetKey ι} {reserve ixReserve : UInt64} {program : ι} {data : IxBytes}
    {entries : BoundEntries ι} {signer : Option (CallSigner ι)} {err : UInt64}
    (all : ∀ i, b.nonDup i = true) (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : data.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (memory : MemStackOr b.sPre s (Written b dirty))
    (run : invokeBoundExt target reserve ixReserve ((slotCursor b idx).slot program) data entries signer
      (slotCursor b idx) err s = .ok () t)
    (wr : ∀ e ∈ entries.list, e.2.1 = true → idx e.1 ∈ dirty ∧ metaIsWritable ms (b.key (idx e.1)) = true)
    (frame : RewardFrame c (commitIx c ms sg t)) :
    MemStackOr b.sPre t (Written b dirty) := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have address := (b.slot_info (all (idx program)))
  have off := keyPtr_toNat_of_lt (a := b.slotPtr (idx program).val) (by have := address.2.1; omega)
  have desc (i : ι) :
      (s.readU64 ((slotCursor b idx).slot i + ABI.accDataLenOffset)).toNat =
        (b.acct (idx i)).data.size := by
    change (s.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset)).toNat = _
    rw [lengths memory all, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
  have pad : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  intro x clear
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => clear (.inl h)
  by_cases hit : ∃ i ∈ dirty, metaIsWritable ms (b.key i) = true ∧
      (b.slotPtr i.val).toNat + 80 ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88
  · obtain ⟨i, _, w, lo, hi⟩ := hit
    exact lengthByte frame (all i) w x lo hi
  refine (call_keeps_readonly ixAligned ixFits aligned fits room ?_ ?_ run
    (Nat.le_trans room.2 high) ?_).trans (memory x clear)
  · intro e _
    rw [desc, pad]
    exact ⟨(b.slot_info (all _)).1, (b.slot_info (all _)).2.1⟩
  · change s.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx program).val)).toNat ∧
      (AccountView.keyPtr (b.slotPtr (idx program).val)).toNat + 32 ≤ 2 ^ 64
    have := address.2.1
    have := address.1
    omega
  · intro e _ allowed
    obtain ⟨other, mem, yes, eq⟩ := allowed
    change accKey s (b.slotPtr (idx other.1).val) = accKey s (b.slotPtr (idx e.1).val) at eq
    rw [named memory all, named memory all] at eq
    have same : idx other.1 = idx e.1 := Classical.byContradiction fun ne =>
      b.key_ne ne (all _) (all _) eq
    have info := wr other mem yes
    rw [same] at info
    rw [desc, pad]
    let i := idx e.1
    change x.toNat < (b.slotPtr i.val).toNat + 40 ∨
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤ x.toNat
    have wide := (b.slot_info (all i)).2.1
    have owner := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have dataPtr : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have forty : (40 : UInt64).toNat = 40 := rfl
    by_cases a : x.toNat < (b.slotPtr i.val).toNat + 40
    · exact .inl a
    by_cases z : x.toNat < (b.slotPtr i.val).toNat + 80
    · exact False.elim (clear (.inr (.inr ⟨i, info.1, by unfold inSpan; omega⟩)))
    by_cases y : x.toNat < (b.slotPtr i.val).toNat + 88
    · exact False.elim (hit ⟨i, info.1, info.2, by omega, y⟩)
    right
    apply Nat.le_of_not_lt
    exact fun h => clear (.inr (.inl ⟨i, List.mem_map_of_mem info.1, all i, by unfold inSpanNat; omega⟩))

end Percolator.Futarchy.GovernanceBridge.LiveFrame
