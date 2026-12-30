import LeanSVM.Verify.TransferAccepted
import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Futarchy.Impl.SeedPool
import Percolator.Verify.FutarchyMarketFrames

/-!
# Memory effects of the two signed SPL Transfer instructions in Seed.activate

Each invocation gets its own slot headers. The base payment may change
lamports, so a global unchanged-header premise for the quote payment would
be too strong. Only the token program and the three passed headers matter.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.SeedPayment
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.TxForward
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CallRecord
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open Percolator.Futarchy.Seed

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

/-- The successful opcode 3 branch writes the same transfer result as
    TransferChecked. No assumption about delegate or native status is needed. -/
private theorem wrote {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {s d a : CpiAccountInfo}
    (token : isSplTokenV1Inv mem inv) (length : inv.dataLen = 9) (op : mem inv.dataPtr = 3)
    (found : resolveDefaultCpiInfos mem inv = some [s, d, a])
    (other : memEq32 mem s.keyPtr d.keyPtr = false)
    (accepted : defaultCpiHandler mem inv = (0, mem')) :
    s.dataLen = 165 ∧ d.dataLen = 165 ∧
      mem' = splTransferResultMem mem s d a (memReadU64 mem (inv.dataPtr + 1)) := by
  let amount := memReadU64 mem (inv.dataPtr + 1)
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags token
  have one : ¬ inv.dataLen < 1 := by rw [length]; decide
  have nine : ¬ inv.dataLen < 9 := by rw [length]; decide
  unfold defaultCpiHandler at accepted
  simp only [notSystem, isToken, one, nine, op, found, Bool.false_eq_true, ↓reduceIte,
    show ((3 : UInt8) == 3) = true by decide] at accepted
  by_cases invalid : (!(cpiCalleeIsWritable mem inv 0 s && cpiCalleeIsWritable mem inv 1 d &&
      cpiCalleeIsSigner mem inv 2 a && memEq32 mem s.ownerPtr inv.progKeyPtr &&
      memEq32 mem d.ownerPtr inv.progKeyPtr && (s.dataLen == 165) && (d.dataLen == 165) &&
      (mem (s.dataPtr + 108) == 1) && (mem (d.dataPtr + 108) == 1) && memEq32 mem s.dataPtr d.dataPtr)) = true
  · simp only [invalid, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [invalid, Bool.false_eq_true, ↓reduceIte] at accepted
  have valid := Bool.eq_false_iff.mpr invalid
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨_, ls⟩, ld⟩, _⟩, _⟩, _⟩ := valid
  refine ⟨ls, ld, ?_⟩
  by_cases mismatch : ((memReadU32 mem (s.dataPtr + 109) != 0) != (memReadU32 mem (d.dataPtr + 109) != 0)) = true
  · simp only [mismatch, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [mismatch, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases refused : (!(if memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr then
      decide (memReadU64 mem (s.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)) else memEq32 mem (s.dataPtr + 32) a.keyPtr)) = true
  · simp only [refused, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [refused, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases short : memReadU64 mem (s.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
  · simp only [short, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [short, other, Bool.false_eq_true, ↓reduceIte] at accepted
  let m := splBalanceMem mem s d a amount
  let debit := memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
    (memReadU64 mem (s.dataPtr + 64) - amount)
  let balance := memReadU64 debit (d.dataPtr + 64)
  change (if balance + amount < balance then (1, mem)
    else if (memReadU32 mem (s.dataPtr + 109) != 0) = true then
      if (decide (memReadU64 m s.lamportsPtr < amount) ||
          decide (memReadU64 m d.lamportsPtr + amount < memReadU64 m d.lamportsPtr)) = true then (1, mem)
      else (0, memWriteU64 (memWriteU64 m s.lamportsPtr (memReadU64 m s.lamportsPtr - amount))
          d.lamportsPtr (memReadU64 m d.lamportsPtr + amount))
    else (0, m)) = (0, mem') at accepted
  split at accepted
  · exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  split at accepted
  · rename_i native
    split at accepted
    · exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
    unfold splTransferResultMem
    rw [ite_eq_left native]
    exact (Prod.mk.inj accepted).2.symm
  · rename_i ordinary
    unfold splTransferResultMem
    rw [ite_eq_right ordinary]
    exact (Prod.mk.inj accepted).2.symm

/-- Resolve the three concrete metadata entries using the invocation's
    actual caller slots. Only the two writable views must be non-programs. -/
private theorem resolved {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {s d a : CpiAccountInfo} {m n r : CpiAccountMeta}
    (infos : inv.infos = [s, d, a])
    (metas : decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m, n, r])
    (ms : m.pubkeyPtr = s.keyPtr) (nd : n.pubkeyPtr = d.keyPtr) (ra : r.pubkeyPtr = a.keyPtr)
    (sd : memEq32 mem s.keyPtr d.keyPtr = false)
    (sa : memEq32 mem s.keyPtr a.keyPtr = false) (da : memEq32 mem d.keyPtr a.keyPtr = false)
    (first : cpiNoProgramRecord mem inv.callerSlots s.keyPtr)
    (second : cpiNoProgramRecord mem inv.callerSlots d.keyPtr)
    (accepted : defaultCpiHandler mem inv = (0, mem')) :
    ∃ auth, resolveDefaultCpiInfos mem inv = some [s, d, auth] := by
  have fs : inv.infos.find? (fun i => memEq32 mem i.keyPtr m.pubkeyPtr) = some s := by
    simp only [infos, List.find?_cons, ms, memEq32_self]
  have fd : inv.infos.find? (fun i => memEq32 mem i.keyPtr n.pubkeyPtr) = some d := by
    simp only [infos, List.find?_cons, nd, sd, memEq32_self]
  have fa : inv.infos.find? (fun i => memEq32 mem i.keyPtr r.pubkeyPtr) = some a := by
    simp only [infos, List.find?_cons, ra, sa, da, memEq32_self]
  obtain ⟨auth, _, three⟩ := resolveCpiMetaInfos_cons_taken (ms := []) (slots := inv.callerSlots) fa rfl
  obtain ⟨_, takenD, two⟩ := resolveCpiMetaInfos_cons_taken fd three
  rw [nd] at takenD
  obtain rfl := takenD.eq_of_noProgramRecord second
  obtain ⟨_, takenS, one⟩ := resolveCpiMetaInfos_cons_taken fs two
  rw [ms] at takenS
  obtain rfl := takenS.eq_of_noProgramRecord first
  refine ⟨auth, ?_⟩
  have some_ : resolveDefaultCpiInfos mem inv ≠ none := by
    intro no
    unfold defaultCpiHandler at accepted
    rw [no] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  unfold resolveDefaultCpiInfos at some_ ⊢
  split
  · rename_i h
    exact (some_ (ite_eq_left h)).elim
  · rw [metas]
    exact one

private theorem offsets (p : AccountView) (wide : p.toNat + 253 < 2 ^ 64) :
    (p + ABI.accLamportsOffset).toNat = p.toNat + 72 ∧
    (p + ABI.accDataLenOffset).toNat = p.toNat + 80 ∧
    (p.dataPtr + 64).toNat = p.toNat + 152 := by
  refine ⟨u64_add_ofNat_toNat_noWrap (k := 72) (by omega),
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega), ?_⟩
  have start := dataPtr_toNat_of_lt (a := p) (by omega)
  change (p.dataPtr + UInt64.ofNat 64).toNat = _
  rw [u64_add_ofNat_toNat_noWrap (k := 64) (by omega)]
  omega

private theorem transferBytes {p q : AccountView} {w : SvmState} {i j : Ptr}
    {a : CpiAccountInfo} {amount : UInt64} {mem : UInt64 → UInt8}
    (hp : p.toNat + 253 < 2 ^ 64) (hq : q.toNat + 253 < 2 ^ 64)
    (apart : p.toNat + 253 ≤ q.toNat ∨ q.toNat + 253 ≤ p.toNat)
    (x : UInt64) (off : ¬ SplTransferFootprintGen p q x) :
    splTransferResultMem mem (expectedCpiInfo w i p) (expectedCpiInfo w j q) a amount x = mem x := by
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n65 : (65 : UInt64).toNat = 65 := rfl
  obtain ⟨lp, _, dp⟩ := offsets _ hp
  obtain ⟨lq, _, dq⟩ := offsets _ hq
  have geometry : SplHandlerGeom (expectedCpiInfo w i p) (expectedCpiInfo w j q) := by
    constructor <;> simp only [expectedCpiInfo, spansDisjoint] <;> omega
  exact splTransferResultMem_frame geometry x (fun h => off (.inl h)) (fun h => off (.inr (.inl h)))
    (fun h => off (.inr (.inr (.inl h)))) (fun h => off (.inr (.inr (.inr h))))

private theorem keptLengths {p q : AccountView} {s t : SvmState}
    (lo : ACC_MEM_LO.toNat ≤ p.toNat) (lo' : ACC_MEM_LO.toNat ≤ q.toNat)
    (hp : p.toNat + 253 < 2 ^ 64) (hq : q.toNat + 253 < 2 ^ 64)
    (apart : p.toNat + 253 ≤ q.toNat ∨ q.toNat + 253 ≤ p.toNat)
    (frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTransferFootprintGen p q x → t.mem x = s.mem x) :
    t.readU64 (p + ABI.accDataLenOffset) = s.readU64 (p + ABI.accDataLenOffset) ∧
    t.readU64 (q + ABI.accDataLenOffset) = s.readU64 (q + ABI.accDataLenOffset) := by
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n65 : (65 : UInt64).toNat = 65 := rfl
  obtain ⟨lp, wp, dp⟩ := offsets _ hp
  obtain ⟨lq, wq, dq⟩ := offsets _ hq
  constructor <;> refine readU64_eq_of_mem_agree (by omega) (fun x h => frame x ?_ ?_)
  all_goals
    unfold inSpanNat at h
    try unfold SplTransferFootprintGen inSpan
    omega

private theorem wireEffect {w u t : SvmState} {call : CpiCallArgs} {tok src dst auth : AccountView}
    {bytes : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec w u call tok bytes [(src, 1, 0), (dst, 1, 0), (auth, 0, 1)] [src, dst, auth])
    (signed : SignedCpiCallSpec call u t)
    (stack : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : AccWindow src ∧ AccWindow dst ∧ AccWindow auth)
    (os : OwnRecord w src) (od : OwnRecord w dst)
    (sd : accKey u src ≠ accKey u dst) (sa : accKey u src ≠ accKey u auth)
    (da : accKey u dst ≠ accKey u auth)
    (hp : src.toNat + 253 < 2 ^ 64) (hq : dst.toNat + 253 < 2 ^ 64)
    (apart : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (token : isSplTokenV1Inv u.mem (call.inv u)) (length : (call.inv u).dataLen = 9)
    (op : u.mem (call.inv u).dataPtr = 3)
    (accepted : defaultCpiHandler u.mem (call.inv u) = (0, proposal call u)) :
    w.readU64 (src + ABI.accDataLenOffset) = 165 ∧ w.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    ∀ x, ¬ SplTransferFootprintGen src dst x → t.mem x = u.mem x := by
  have plain := wire.plain (by
    intro e mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact windows.1
    · exact windows.2.1
    · exact windows.2.2)
  have noS := wire.noProgramRecord stack windows.1 (os.noProgramRecord
    ((plain (src, 1, 0) (by simp)).resolve_left (show (1 : UInt8) ≠ 0 by decide)) rfl)
  have noD := wire.noProgramRecord stack windows.2.1 (od.noProgramRecord
    ((plain (dst, 1, 0) (by simp)).resolve_left (show (1 : UInt8) ≠ 0 by decide)) rfl)
  have diff (x y : AccountView) (h : accKey u x ≠ accKey u y) :
      memEq32 u.mem x.keyPtr y.keyPtr = false := by
    exact Bool.eq_false_iff.mpr fun eq => h ((memEq32_iff_memReadPubkey ..).mp eq)
  have infos := wire.infos
  have metas := wire.metas
  simp only [expectedCpiInfosList] at infos
  simp only [expectedCpiMetasList] at metas
  obtain ⟨r, found⟩ := resolved infos metas rfl rfl rfl (diff _ _ sd) (diff _ _ sa) (diff _ _ da)
    noS noD accepted
  obtain ⟨ls, ld, result⟩ := wrote token length op found (diff _ _ sd) accepted
  refine ⟨ls, ld, fun x off => ?_⟩
  rw [signed.writeback]
  split
  · rw [result]
    exact transferBytes hp hq apart x off
  · rfl

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A single signed activation payment, retaining the resources for the next invocation. -/
theorem perform (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Activate.count → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    (inj : ∀ i j, idx i = idx j → i = j)
    (src dst : Fin Activate.count) (diff : src ≠ dst) (sa : src ≠ Activate.authority)
    (da : dst ≠ Activate.authority) (amount : Funding → UInt64)
    {s t : SvmState} {v : Funding} {new : Unit} {sign : PdaSigner (Fin Activate.count)}
    (reserved : (CallSigner.optReserve (some (.checked sign))).toNat = 160)
    (token : b.key (idx Activate.token) = splTokenProgId)
    (policy : CpiPolicyNested pid s.cpiHandler)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hdr : ∀ i ∈ [src, dst, Activate.authority, Activate.token],
      AccMemUnchanged b.sPre s (b.slotPtr (idx i).val) 88)
    (room : STACK_MEM_LO.toNat + 432 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (Activate.send src dst amount).toAfterSigned sign v c.slot new
      (trailingCursor b idx Activate.count) s = .ok () t) :
    Payment.Effect b (idx src) (idx dst) s t ∧ t.cpiHandler = s.cpiHandler ∧ t.callerSlots = s.callerSlots ∧
    s.stackSp.toNat - 432 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  let p := trailingCursor b idx Activate.count
  let entries : BoundEntries (Fin Activate.count) :=
    .cons src true false <| .cons dst true false <| .cons Activate.authority false true .nil
  let bytes : IxBytes := .u8 3 (.u64 (amount v) .nil)
  let signer : Option (CallSigner (Fin Activate.count)) := some (.checked sign)
  let program := p.slot Activate.token
  have reserve : (CallSigner.optReserve signer).toNat = 160 := reserved
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have lo (i) : ACC_MEM_LO.toNat ≤ (p.slot i).toNat := (b.slot_info (full i)).1
  have wide (i) : (p.slot i).toNat + 253 < 2 ^ 64 := by
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 253 < 2 ^ 64
    omega
  have hd (i) : ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 ≤ 2 ^ 64 :=
    ⟨lo i, by have := wide i; omega⟩
  have win (i) : AccWindow (p.slot i) := ⟨Nat.le_trans gap (lo i), (hd i).2⟩
  have far : s.stackSp.toNat ≤ program.keyPtr.toNat ∧ program.keyPtr.toNat + 32 ≤ 2 ^ 64 := by
    have start : ACC_MEM_LO.toNat ≤ program.toNat := lo _
    have end_ : program.toNat + 253 < 2 ^ 64 := wide _
    rw [keyPtr_toNat_of_lt (by omega)]
    omega
  have space : STACK_MEM_LO.toNat + (16 : UInt64).toNat + (CallSigner.optReserve signer).toNat +
      (256 : UInt64).toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [reserve]
    exact room
  change invokeBoundExt (.account Activate.token) 256 16 program bytes entries signer p Err.incorrectProgramId s =
    .ok () t at run
  have budget : s.stackSp.toNat - 432 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
    obtain ⟨groups, n, w, send, sp, _⟩ := before_tables (ix := bytes) (ixReserve := 16) (by decide) (show bytes.byteLen ≤ 16 by change 9 ≤ 16; decide) space run
    rw [reserve] at sp
    change w.stackSp.toNat = s.stackSp.toNat - 16 - 160 at sp
    obtain ⟨_, _, _, _, frame⟩ := invokeSigned_spec (reserve := 256)
      (entries := toMetaEntries p entries.list) (views := toAccountViews p entries.list) (s := w) (by decide)
      (by change 40 + 16 * 3 + 56 * 3 ≤ 256; decide) ⟨by change 256 ≤ _; omega, by omega⟩ (by
        intro a member
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
        exact hd e.1) send
    have bound : w.stackSp.toNat - 256 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ w.stackSp.toNat := frame.stack
    omega
  obtain ⟨groups, n, w, u, trace, sent, length, _, _, _, handler, _, keep, _, _, _, lensU, below, kept, _⟩ :=
    invokeBoundExt_spec_signer (ix := bytes) (entries := entries) (ixReserve := 16) (reserve := 256) (by decide) (show bytes.byteLen ≤ 16 by change 9 ≤ 16; decide)
      (by decide) (show 40 + 72 * entries.list.length ≤ 256 by change 40 + 72 * 3 ≤ 256; decide)
      space (fun e _ => hd e.1) far.1 far.2 run
  let call := callArgs (s.stackSp - 16 - CallSigner.optReserve signer - 256)
    (toMetaEntries p entries.list) (toAccountViews p entries.list) groups n
  have stack : w.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans below room.2
  have pre (i) (m : i ∈ [src, dst, Activate.authority, Activate.token]) :
      AccMemUnchanged b.sPre w (p.slot i) 88 := by
    intro x hit
    exact (hdr i m x hit).trans (kept x (Nat.le_trans room.2 (Nat.le_trans gap (Nat.le_trans (lo i) hit.1)))).symm
  have owns (i) (m : i ∈ [src, dst, Activate.authority, Activate.token]) : OwnRecord w (p.slot i) := by
    have slots : w.callerSlots = b.sPre.callerSlots :=
      trace.wire.origDataLens.symm.trans (lensU.trans lens)
    refine (OwnRecord.of_bundle b (full i)).of_header slots (hd i).2 ?_
    intro x left right _
    exact (pre i m x ⟨left, right⟩).symm
  have key (i) (m : i ∈ [src, dst, Activate.authority, Activate.token]) : accKey u (p.slot i) = b.key (idx i) := by
    have here : accKey s (p.slot i) = b.key (idx i) :=
      (b.slot_hdr_info_of_unchanged (full i) (hdr i m)).1
    exact (key_eq_abv _ (lo i) (by have := wide i; omega) (fun x hx => keep x (Nat.le_trans room.2 (Nat.le_trans gap hx)))).trans here
  have distinct (i j) (mi : i ∈ [src, dst, Activate.authority, Activate.token])
      (mj : j ∈ [src, dst, Activate.authority, Activate.token]) (h : i ≠ j) :
      accKey u (p.slot i) ≠ accKey u (p.slot j) := by
    rw [key i mi, key j mj]
    exact b.key_ne (fun eq => h (inj _ _ eq)) (full _) (full _)
  have programId : memReadPubkey u.mem (call.inv u).progKeyPtr = splTokenProgId := by
    have ptr : (call.inv u).progKeyPtr = program.keyPtr := trace.wire.programPtr
    rw [ptr]
    exact (key Activate.token (by simp)).trans token
  have classic : isSplTokenV1Inv u.mem (call.inv u) :=
    ⟨congrArg Pubkey.w0 programId, congrArg Pubkey.w1 programId, congrArg Pubkey.w2 programId, congrArg Pubkey.w3 programId⟩
  have tag : u.mem (call.inv u).dataPtr = 3 := by
    change u.mem (call.inv u).dataPtr :: memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 =
      3 :: u64ToLeBytes (amount v) at sent
    exact (List.cons.inj sent).1
  have accepted : defaultCpiHandler u.mem (call.inv u) = (0, proposal call u) := by
    have ok : u.cpiHandler u.mem (call.inv u) = (0, proposal call u) := trace.signed.success
    have rule : CpiPolicyNested pid u.cpiHandler := handler.symm ▸ policy
    rw [rule.1 _ _ (.inr ⟨classic, by rw [tag]; decide⟩)] at ok
    exact ok
  have apart : (p.slot src).toNat + 253 ≤ (p.slot dst).toNat ∨ (p.slot dst).toNat + 253 ≤ (p.slot src).toNat := by
    change (b.slotPtr (idx src).val).toNat + 253 ≤ (b.slotPtr (idx dst).val).toNat ∨
      (b.slotPtr (idx dst).val).toNat + 253 ≤ (b.slotPtr (idx src).val).toNat
    rcases slotDisjoint (fun eq => diff (inj src dst eq)) (full src) (full dst) with h | h <;> omega
  obtain ⟨first, second, moved⟩ := wireEffect (src := p.slot src) (dst := p.slot dst) (auth := p.slot Activate.authority)
    (call := call) trace.wire trace.signed stack ⟨win _, win _, win _⟩ (owns src (by simp)) (owns dst (by simp))
    (distinct _ _ (by simp) (by simp) diff) (distinct _ _ (by simp) (by simp) sa) (distinct _ _ (by simp) (by simp) da)
    (wide _) (wide _) apart classic length tag accepted
  have frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (p.slot src) (p.slot dst) x → t.mem x = s.mem x := fun x high off =>
    (moved x off).trans (keep x (Nat.le_trans room.2 (Nat.le_trans gap high)))
  have size (i) (m : i ∈ [src, dst, Activate.authority, Activate.token])
      (len : w.readU64 (p.slot i + ABI.accDataLenOffset) = 165) :
      (b.acct (idx i)).data.size = 165 ∧ s.readU64 (p.slot i + ABI.accDataLenOffset) = 165 := by
    have initial := (b.slot_hdr_info_of_unchanged (full i) (hdr i m)).2.2.1
    have atCall := (b.slot_hdr_info_of_unchanged (full i) (pre i m)).2.2.1
    have eq := congrArg UInt64.toNat (len.symm.trans atCall)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)] at eq
    exact ⟨eq.symm, initial.trans (atCall.symm.trans len)⟩
  have a := size src (by simp) first
  have z := size dst (by simp) second
  have lengths := keptLengths (lo src) (lo dst) (wide src) (wide dst) apart frame
  obtain ⟨_, _, _, _, _, _, _, _, same⟩ := trace.signed.run.preserves_caller_meta
  exact ⟨⟨a.1, z.1, lengths.1.trans a.2, lengths.2.trans z.2, frame⟩, same.trans handler,
    (CallLinked.lens_of_step trace.signed.run).trans lensU, budget⟩

end Percolator.Futarchy.GovernanceBridge.SeedPayment
