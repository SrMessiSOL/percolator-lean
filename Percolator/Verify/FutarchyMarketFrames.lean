import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Futarchy.Impl.SpotTrade

/-!
# Ledger frame for a pair of classic SPL payments

The first transfer may change native lamports, so the original unchanged
header premise is not available for every slot before the second transfer.
Use the first payment's byte footprint to recover precisely the headers
that the second payment needs. The two effects then compose at commit.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward LeanSVM.Verify.CallLinked
open Percolator.Futarchy.Spot

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

namespace Payment

private theorem tablesLoad (p o : UInt64) : KeepsTables (loadU64 p o) := by
  intro s v t run
  obtain ⟨_, rfl⟩ := loadU64_ok_elim run
  exact ⟨rfl, rfl⟩

private theorem tablesAddr (p o : UInt64) : KeepsTables (inputAddr p o) := by
  intro s v t run
  obtain ⟨_, rfl⟩ := inputAddr_inv run
  exact ⟨rfl, rfl⟩

private theorem tablesExec (tok a amount : UInt64) (decimals : UInt8) :
    KeepsTables (mirrorExecTransferChecked tok a amount decimals 0) := by
  unfold mirrorExecTransferChecked
  exact (tablesLoad _ _).bind fun _ => (tablesAddr _ _).bind fun _ =>
    (tablesLoad _ _).bind fun _ => (tablesAddr _ _).bind fun _ =>
    (tablesLoad _ _).bind fun _ => (tablesAddr _ _).bind fun _ =>
    (tablesLoad _ _).bind fun _ => (tablesAddr _ _).bind fun _ =>
    (KeepsTables.stack _).bind fun buf =>
    (KeepsTables.store8 _ _ _).bind fun _ => (KeepsTables.store64 _ _ _).bind fun _ =>
    (KeepsTables.store8 _ _ _).bind fun _ =>
    (KeepsTables.writeMeta _ _ _ _).bind fun _ => (KeepsTables.writeMeta _ _ _ _).bind fun _ =>
    (KeepsTables.writeMeta _ _ _ _).bind fun _ => (KeepsTables.writeMeta _ _ _ _).bind fun _ =>
    (KeepsTables.writeInfo _ _).bind fun _ => (KeepsTables.writeInfo _ _).bind fun _ =>
    (KeepsTables.writeInfo _ _).bind fun _ => (KeepsTables.writeInfo _ _).bind fun _ =>
    (KeepsTables.instruction _ _ _ _ _ _).bind fun _ =>
    KeepsTables.call ⟨buf, buf + 104, 4, 0, 0⟩

theorem tablesUnsigned (tok src mint dst auth amount : UInt64) (decimals : UInt8) :
    KeepsTables (CPI.tokenTransferChecked tok src mint dst auth amount decimals) := by
  change KeepsTables (do
    let a ← stackAlloc 32
    storeU64 a 0 src
    storeU64 a 8 mint
    storeU64 a 16 dst
    storeU64 a 24 auth
    mirrorExecTransferChecked tok a amount decimals 0)
  exact (KeepsTables.stack _).bind fun _ =>
    (KeepsTables.store64 _ _ _).bind fun _ => (KeepsTables.store64 _ _ _).bind fun _ =>
    (KeepsTables.store64 _ _ _).bind fun _ => (KeepsTables.store64 _ _ _).bind fun _ =>
    tablesExec _ _ _ _

variable {b : TxSlotBundle c ms sg ix pid ms.length}
  {src dst : Fin ms.length} {s t : SvmState}

structure Effect (b : TxSlotBundle c ms sg ix pid ms.length)
    (src dst : Fin ms.length) (s t : SvmState) : Prop where
  source : (b.acct src).data.size = 165
  dest : (b.acct dst).data.size = 165
  newSource : t.readU64 (b.slotPtr src.val + ABI.accDataLenOffset) = 165
  newDest : t.readU64 (b.slotPtr dst.val + ABI.accDataLenOffset) = 165
  frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x

/-- Only flags, key and length need to be preserved across earlier calls.
    Owner and lamports are absent from this premise. -/
def Header (initial now : SvmState) (p : AccountView) : Prop :=
  ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 88 →
    (x.toNat < p.toNat + 40 ∨ p.toNat + 80 ≤ x.toNat) → now.mem x = initial.mem x

private theorem headerInfo {i : Fin ms.length} (full : b.nonDup i = true)
    (hdr : Header b.sPre s (b.slotPtr i.val)) :
    accKey s (b.slotPtr i.val) = b.key i ∧
    s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  let a := b.slotPtr i.val
  have fits : a.toNat + 88 < 2 ^ 64 := (slot_accPtrOk b full).2
  have initial := b.slot_hdr_info_of_unchanged (s := b.sPre) full (fun _ _ => rfl)
  have key : (AccountView.keyPtr a).toNat = a.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have len : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  refine ⟨Eq.trans ?_ initial.1, Eq.trans ?_ initial.2.2.1⟩
  · exact readPubkey_eq_of_memEqRange (s1 := s) (s2 := b.sPre) (a := AccountView.keyPtr a) (by omega)
      fun x hx => by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        exact hdr x (by change a.toNat ≤ _; omega) (by change _ < a.toNat + 88; omega)
          (Or.inl (by change _ < a.toNat + 40; omega))
  · exact readU64_eq_of_mem_agree (s1 := s) (s2 := b.sPre) (p := a + ABI.accDataLenOffset) (by omega)
      fun x hx => by
        unfold inSpanNat at hx
        exact hdr x (by change a.toNat ≤ _; omega) (by change _ < a.toNat + 88; omega)
          (Or.inr (by change a.toNat + 80 ≤ _; omega))

theorem performWith {ι α β : Type} (spl : SplTransferCall ι α β)
    (classic : spl.programs = .classic) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true)
    (distinct : idx spl.src ≠ idx spl.dst) (policy : CpiPolicyNested pid s.cpiHandler)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hdr : ∀ i ∈ [spl.src, spl.dst, spl.authAcct], Header b.sPre s (b.slotPtr (idx i).val))
    (low : spl.auth.minStack ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {v : α} {u : β} (run : spl.run v u (Query.slotCursor b idx) s = .ok () t) :
    Effect b (idx spl.src) (idx spl.dst) s t ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ who, spl.auth = .signer who → t.stackSp = s.stackSp - 376 ∧ t.callerSlots = s.callerSlots) := by
  obtain ⟨allowed, sent⟩ := spl.run_ok_iff.mp run
  rw [classic] at allowed
  have tokId : accKey s (b.slotPtr (idx spl.tokProg).val) = splTokenProgId := by
    change (accKey s (b.slotPtr (idx spl.tokProg).val) == splTokenProgId) = true at allowed
    exact eq_of_beq allowed
  have model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 →
      s.cpiHandler mem inv = defaultCpiHandler mem inv :=
    fun mem inv token tag => policy.1 mem inv (Or.inr ⟨token, by rw [tag]; decide⟩)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have tok := b.slot_info (full spl.tokProg)
  have mint := b.slot_info (full spl.mint)
  have authority := b.slot_info (full spl.authAcct)
  have tokNW : (b.slotPtr (idx spl.tokProg).val).toNat + 88 < 2 ^ 64 := by have := tok.2.1; omega
  have mintNW : (b.slotPtr (idx spl.mint).val).toNat + 170 < 2 ^ 64 := by have := mint.2.1; omega
  have authNW : (b.slotPtr (idx spl.authAcct).val).toNat + 88 < 2 ^ 64 := by have := authority.2.1; omega
  have records (i : ι) (mem : i ∈ [spl.src, spl.dst, spl.authAcct]) :
      OwnRecord s (b.slotPtr (idx i).val) := by
    refine (OwnRecord.of_bundle b (full i)).of_header lens (Nat.le_of_lt (slot_accPtrOk b (full i)).2)
      (hdr i mem)
  have info (i : ι) (mem : i ∈ [spl.src, spl.dst, spl.authAcct]) :=
    headerInfo (full i) (hdr i mem)
  have hs := info spl.src (by simp)
  have hd := info spl.dst (by simp)
  have wide (i : ι) (mem : i ∈ [spl.src, spl.dst, spl.authAcct]) :
      (b.slotPtr (idx i).val).toNat + 88 +
        (s.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 := by
    rw [(info i mem).2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
    have := (b.slot_info (full i)).2.1
    omega
  have keys : accKey s (b.slotPtr (idx spl.src).val) ≠ accKey s (b.slotPtr (idx spl.dst).val) := by
    rw [hs.1, hd.1]
    exact b.key_ne distinct (full _) (full _)
  have apart : spansDisjoint (b.slotPtr (idx spl.src).val) 253 (b.slotPtr (idx spl.dst).val) 253 := by
    have val : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    rw [val]
    rcases slotDisjoint distinct (full _) (full _) with h | h
    · left; omega
    · right; omega
  have size (i : ι) (mem : i ∈ [spl.src, spl.dst, spl.authAcct])
      (len : s.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset) = 165) :
      (b.acct (idx i)).data.size = 165 := by
    have eq := congrArg UInt64.toNat (len.symm.trans (info i mem).2)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)] at eq
    exact eq.symm
  have srcRec := records spl.src (by simp)
  have dstRec := records spl.dst (by simp)
  have authRec := records spl.authAcct (by simp)
  have ws := wide spl.src (by simp)
  have wd := wide spl.dst (by simp)
  cases auth : spl.auth with
  | signer k =>
    rw [auth] at low
    have exec : CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx k).val)
        (spl.amount v u) (spl.decimals v) s = .ok () t := by
      simpa [SplTransferCall.send, auth, slotCursor] using sent
    obtain ⟨⟨sp, handler, _, _, _, _, _, _, _, _, afterS, afterD, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, frame, _, _, _, beforeS, beforeD, _, _, _⟩, _⟩ :=
      tokenTransferChecked_general_ok_of_model model rfl low high tok.1 tokNW tokId (b.slot_info (full spl.src)).1 ws
        (b.slot_info (full spl.dst)).1 wd mint.1 mintNW authority.1 authNW keys apart srcRec dstRec authRec
        (by simpa [SplTransferCall.authAcct, SplAuthKind.acct, auth] using exec)
    exact ⟨⟨size spl.src (by simp) beforeS, size spl.dst (by simp) beforeD, afterS, afterD, frame⟩,
      handler, fun _ _ => ⟨sp, (tablesUnsigned _ _ _ _ _ _ _ _ _ _ exec).2⟩⟩
  | pda k tag seedAcct bump =>
    rw [auth] at low
    have seed := accPtr_key_bounds (slot_accPtrOk b (full seedAcct))
    obtain ⟨⟨_, handler, _, _, _, _, _, _, _, _, afterS, afterD, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, frame, _, _, _, beforeS, beforeD, _, _, _⟩, _⟩ :=
      tokenTransferCheckedSigned_general_ok_spec_of_model model rfl low high tok.1 tokNW tokId (b.slot_info (full spl.src)).1 ws
        (b.slot_info (full spl.dst)).1 wd mint.1 mintNW authority.1 authNW seed.1 seed.2 keys apart srcRec dstRec authRec
        (by simpa [SplTransferCall.send, auth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using sent)
    refine ⟨⟨size spl.src (by simp) beforeS, size spl.dst (by simp) beforeD, afterS, afterD, frame⟩,
      handler, fun _ impossible => ?_⟩
    cases impossible

theorem perform {ι α β : Type} (spl : SplTransferCall ι α β)
    (classic : spl.programs = .classic) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true)
    (distinct : idx spl.src ≠ idx spl.dst) (policy : CpiPolicyNested pid s.cpiHandler)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hdr : ∀ i ∈ [spl.src, spl.dst, spl.authAcct], AccMemUnchanged b.sPre s (b.slotPtr (idx i).val) 88)
    (low : spl.auth.minStack ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {v : α} {u : β} (run : spl.run v u (Query.slotCursor b idx) s = .ok () t) :
    Effect b (idx spl.src) (idx spl.dst) s t ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ who, spl.auth = .signer who → t.stackSp = s.stackSp - 376 ∧ t.callerSlots = s.callerSlots) := by
  exact performWith spl classic idx full distinct policy lens
    (fun i mem x lo hi _ => (hdr i mem x ⟨lo, hi⟩).symm) low high run

/-- Readback outside the two slots, expressed with actual serialized indices
    so that it also covers suffix accounts absent from the handler cursor. -/
theorem outside (effect : Effect b src dst s t)
    (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    {j : Nat} (hj : j < ms.length)
    (nd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (ns : src.val ≠ j) (ndst : dst.val ≠ j)
    {x : UInt64} (lo : (b.slotPtr j).toNat ≤ x.toNat)
    (hi : x.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    t.mem x = s.mem x := by
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have high : ACC_MEM_LO.toNat ≤ x.toNat :=
    Nat.le_trans (serializeTx_slot_info c ms sg ix pid b.hB hj nd).1 lo
  have avoid {i : Fin ms.length} (full : b.nonDup i = true) (ne : i.val ≠ j) :
      ¬ ((b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 253) := by
    have disj := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB i.isLt hj ne (b.hNonDup _ full) nd
      (x := x) (by
        change (b.slotPtr j).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j).toNat +
          (88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
        omega)
    change ¬ ((b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat +
      (88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)) at disj
    omega
  have beyond {i : Fin ms.length} (full : b.nonDup i = true) (ne : i.val ≠ j) :
      ¬ inSpan (AccountView.dataPtr (b.slotPtr i.val) + 64) 65 x ∧
      ¬ inSpan (AccountView.dataPtr (b.slotPtr i.val) + 64) 8 x ∧
      ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n64 : (64 : UInt64).toNat = 64 := rfl
    have n65 : (65 : UInt64).toNat = 65 := rfl
    have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have apart := avoid full ne
    have wide := (b.slot_info full).2.1
    have data := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have amount := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr i.val)) (b := 64) (by omega)
    have lam := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accLamportsOffset) (by omega)
    unfold inSpan
    omega
  have a := beyond hs ns
  have z := beyond hd ndst
  apply effect.frame x high
  intro hit
  unfold SplTransferFootprintGen at hit
  exact hit.elim a.1 (fun rest => rest.elim z.2.1 (fun lam => lam.elim a.2.2 z.2.2))

theorem headers (effect : Effect b src dst s t)
    (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    {i : Fin ms.length} (full : b.nonDup i = true)
    (ns : src ≠ i) (nd : dst ≠ i)
    (pre : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    AccMemUnchanged b.sPre t (b.slotPtr i.val) 88 := by
  intro x hit
  have len : (88 : UInt64).toNat = 88 := rfl
  refine (pre x hit).trans (outside effect hs hd i.isLt (b.hNonDup i full)
    (fun e => ns (Fin.ext e)) (fun e => nd (Fin.ext e)) hit.1 ?_).symm
  unfold inSpan at hit
  omega

theorem tokenSize {i : Fin ms.length} (full : b.nonDup i = true)
    (was : (b.acct i).data.size = 165)
    (now : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (b.key i)).data.size = 165 ∧
    ((commitIx c ms sg t).acctOrEmpty (b.key i)).data.size = 165 := by
  refine ⟨was, ?_⟩
  cases wr : metaIsWritable ms (b.key i) with
  | false =>
    have same : (commitIx c ms sg t).accts (b.key i) = c.accts (b.key i) := by
      rcases commitIx_accts_cases c ms sg t (b.key i) with same | ⟨_, _, _, w, _⟩
      · exact same
      · rw [wr] at w
        cases w
    unfold Chain.acctOrEmpty
    rw [same]
    exact was
  | true =>
    rw [commit_slot b full wr]
    unfold readChainAcctFromSlot
    rw [now]
    exact readByteArray_size ..

theorem untouchedLength (effect : Effect b src dst s t)
    (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    {i : Fin ms.length} (full : b.nonDup i = true)
    (ns : src ≠ i) (nd : dst ≠ i) :
    t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
  have wide := (b.slot_info full).2.1
  have k : ABI.accDataLenOffset.toNat = 80 := rfl
  have start := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  refine readU64_eq_of_mem_agree (by omega) fun x hit => outside effect hs hd i.isLt (b.hNonDup i full)
    (fun e => ns (Fin.ext e)) (fun e => nd (Fin.ext e)) ?_ ?_
  all_goals unfold inSpanNat at hit; omega

end Payment

open Payment in
theorem swapFrame (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Swap.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true)
    (inj : ∀ i j, idx i = idx j → i = j)
    {before done : SvmState} {v : Order} {new : Trade}
    (memory : MemStackOr b.sPre before (dirtyData b (slotsListN 1 fun _ => idx Swap.pool)))
    (low : before.stackSp = STACK_MEM_HI - 184)
    (policy : CpiPolicyNested pid before.cpiHandler)
    (lens : before.callerSlots = b.sPre.callerSlots)
    (run : (Swap.receiveInput.run v new (Query.slotCursor b idx) >>= fun _ =>
        Swap.payOutput.run v new (Query.slotCursor b idx)) before = .ok () done)
    (agree : ∀ j, d.accts j = (commitIx c ms sg done).accts j) :
    ∀ j, d.accts j = (commitIx c ms sg before).accts j ∨
      (144 < (c.acctOrEmpty j).data.size ∧ 144 < (d.acctOrEmpty j).data.size) := by
  obtain ⟨u, mid, paid, sent⟩ := (bind_ok_iff ..).mp run
  cases u
  have ne {i j : Fin Swap.count} (h : i ≠ j) : idx i ≠ idx j := fun e => h (inj i j e)
  obtain ⟨first, handler, rest⟩ := perform Swap.receiveInput rfl idx full (ne (by decide)) policy lens
    (fun i _ => b.hdr_unchanged_of_inDirtyDataSlots memory (full i))
    (by rw [low]; decide) (by rw [low]; decide) paid
  obtain ⟨sp, slots⟩ := rest Swap.trader rfl
  rw [low] at sp
  have hdr (i : Fin Swap.count) (m : i ∈ [Swap.payOutput.src, Swap.payOutput.dst, Swap.payOutput.authAcct]) :
      AccMemUnchanged b.sPre mid (b.slotPtr (idx i).val) 88 := by
    apply headers first (full _) (full _) (full i)
    · apply ne; revert m; revert i; decide
    · apply ne; revert m; revert i; decide
    · exact b.hdr_unchanged_of_inDirtyDataSlots memory (full i)
  obtain ⟨second, _, _⟩ := perform Swap.payOutput rfl idx full (ne (by decide))
    (by rw [handler]; exact policy) (slots.trans lens) hdr
    (by rw [sp]; decide) (by rw [sp]; decide) sent
  intro j
  have large {i : Fin ms.length} (h : b.nonDup i = true) (eq : j = b.key i)
      (was : (b.acct i).data.size = 165) (now : done.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      144 < (c.acctOrEmpty j).data.size ∧ 144 < (d.acctOrEmpty j).data.size := by
    subst j
    obtain ⟨a, z⟩ := tokenSize h was now
    have e : d.acctOrEmpty (b.key i) = (commitIx c ms sg done).acctOrEmpty (b.key i) := by
      unfold Chain.acctOrEmpty
      rw [agree]
    rw [a, e, z]
    decide
  by_cases a : j = b.key (idx Swap.payOutput.src)
  · exact .inr (large (full _) a second.source second.newSource)
  by_cases z : j = b.key (idx Swap.payOutput.dst)
  · exact .inr (large (full _) z second.dest second.newDest)
  by_cases x : j = b.key (idx Swap.receiveInput.src)
  · exact .inr (large (full _) x first.source
      ((untouchedLength second (full _) (full _) (full Swap.receiveInput.src)
        (ne (by decide)) (ne (by decide))).trans first.newSource))
  by_cases y : j = b.key (idx Swap.receiveInput.dst)
  · exact .inr (large (full _) y first.dest
      ((untouchedLength second (full _) (full _) (full Swap.receiveInput.dst)
        (ne (by decide)) (ne (by decide))).trans first.newDest))
  refine .inl ((agree j).trans (commitIx_agree b.hB ?_ ?_))
  · intro k hk key nd w from_ to_
    have apart (i : Fin Swap.count) (diff : j ≠ b.key (idx i)) : (idx i).val ≠ k := fun same => diff (by
      change j = (ms[(idx i).val]'(idx i).isLt).key
      subst same
      exact key.symm)
    rw [← key] at to_
    exact (outside second (full _) (full _) hk nd (apart _ a) (apart _ z) from_ to_).trans
      (outside first (full _) (full _) hk nd (apart _ x) (apart _ y) from_ to_)
  · intro k hk key nd
    exact (len_after_writes b memory hk nd).trans (by rw [key])

end Percolator.Futarchy.GovernanceBridge
