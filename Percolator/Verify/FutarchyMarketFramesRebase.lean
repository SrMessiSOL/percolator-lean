import LeanSVM.Verify.CpiCallerReread
import Percolator.Verify.FutarchyMarketFramesRedeem

/-!
# Calling another instruction after one or more payments

The owner and lamports in a writable account may have changed. Re-read
these fields at the original addresses before using the native CPI lemmas.
The data lengths, slot table, privileges and commit of any later state
are the same under the two serializations.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.HandlerCpiWriteback

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {keys : List Pubkey}

namespace Readback

def read (c d : Chain) (keys : List Pubkey) : Chain :=
  { c with
    accts := fun k => if k ∈ keys then some { c.acctOrEmpty k with
      owner := (d.acctOrEmpty k).owner, lamports := (d.acctOrEmpty k).lamports } else c.accts k
    keysConsistent := by
      intro k a same
      split at same
      · obtain rfl := Option.some.inj same
        exact HandlerCpiWriteback.acctOrEmpty_key c k
      · exact c.keysConsistent k a same }

theorem account (c d : Chain) (keys : List Pubkey) (k : Pubkey) :
    (read c d keys).acctOrEmpty k =
      if k ∈ keys then { c.acctOrEmpty k with
        owner := (d.acctOrEmpty k).owner, lamports := (d.acctOrEmpty k).lamports }
      else c.acctOrEmpty k := by
  by_cases mem : k ∈ keys <;> simp [Chain.acctOrEmpty, read, mem]

theorem bytes (c d : Chain) (keys : List Pubkey) (k : Pubkey) :
    ((read c d keys).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  rw [account]
  split <;> rfl

theorem executable (c d : Chain) (keys : List Pubkey) (k : Pubkey) :
    ((read c d keys).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  rw [account]
  split <;> rfl

def patch (d : Chain) (keys : List Pubkey) (a : SerializedAccSpec) : SerializedAccSpec :=
  { a with
    owner := if a.isDup then a.owner else if a.key ∈ keys then (d.acctOrEmpty a.key).owner else a.owner
    lamports := if a.isDup then a.lamports else if a.key ∈ keys then (d.acctOrEmpty a.key).lamports else a.lamports }

theorem image (c d : Chain) (keys : List Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (seen : List Pubkey) (xs : List TxAccMeta) :
    txAccSpecsAux (read c d keys) ms sg seen xs = (txAccSpecsAux c ms sg seen xs).map (patch d keys) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons m xs ih =>
    simp only [txAccSpecsAux, List.map_cons, ih]
    congr 1
    cases findKeyIdx m.key seen.reverse with
    | some _ => rfl
    | none => by_cases h : m.key ∈ keys <;> simp [patch, account, h]

theorem specs (c d : Chain) (keys : List Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) :
    txAccSpecs (read c d keys) ms sg = (txAccSpecs c ms sg).map (patch d keys) :=
  image c d keys ms sg [] ms

theorem offsets (d : Chain) (keys : List Pubkey) (ss : List SerializedAccSpec) (j : Nat) :
    accOffsetNat (ss.map (patch d keys)) j = accOffsetNat ss j :=
  CpiCallerFrame.accOffsetNat_congr List.length_map (fun i hi hj => by rw [List.getElem_map]; rfl) j

theorem address (d : Chain) (keys : List Pubkey) (ss : List SerializedAccSpec) (j : Nat) :
    accPtr ACC_MEM_LO (ss.map (patch d keys)) j = accPtr ACC_MEM_LO ss j := by
  unfold accPtr
  rw [offsets]

theorem total (d : Chain) (keys : List Pubkey) (ss : List SerializedAccSpec) :
    totalAccsBytes (ss.map (patch d keys)) = totalAccsBytes ss := by
  unfold totalAccsBytes
  rw [List.length_map, offsets]

theorem bounds (valid : AgaveTxBounds c ms sg ix) (d : Chain) (keys : List Pubkey) :
    AgaveTxBounds (read c d keys) ms sg ix := by
  refine ⟨valid.1, fun m member => ?_, ?_⟩
  · rw [bytes]
    exact valid.2.1 m member
  · rw [specs, total]
    exact valid.2.2

theorem tables (c d : Chain) (keys : List Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    (serializeTx (read c d keys) ms sg ix pid).callerSlotPrivileges =
      (serializeTx c ms sg ix pid).callerSlotPrivileges ∧
    (serializeTx (read c d keys) ms sg ix pid).callerSlots = (serializeTx c ms sg ix pid).callerSlots := by
  simp only [serializeTx, specs, List.length_map, address, callerSlotsOfSpecs]
  constructor
  · apply congrArg pinCpiCallerSlots
    funext p
    congr 1
    funext j
    rw [List.getElem?_map]
    cases (txAccSpecs c ms sg)[j]? <;> rfl
  · congr 1
    funext j
    simp only [List.getElem?_map]
    cases (txAccSpecs c ms sg)[j]? <;> rfl

private theorem slotOutside (a : SerializedAccSpec) (data : ByteArray) (rel : Nat)
    (outside : rel < 40 ∨ 80 ≤ rel) :
    slotByte (patch d keys a) data rel = slotByte a data rel := by
  unfold slotByte
  by_cases lo : rel < 40
  · simp only [patch, lo, ↓reduceIte]
  · have hi := outside.resolve_left lo
    simp only [patch, lo, show ¬ rel < 72 by omega, show ¬ rel < 80 by omega, ↓reduceIte]

private theorem readOutside (c d : Chain) (keys : List Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (seen : List Pubkey) (xs : List TxAccMeta) (rel : Nat)
    (free : ∀ i (hi : i < xs.length), xs[i].key ∈ keys →
      rel < accOffsetNat (txAccSpecsAux c ms sg seen xs) i + 40 ∨
      accOffsetNat (txAccSpecsAux c ms sg seen xs) i + 80 ≤ rel) :
    readAccsMem (read c d keys) rel (xs.zip (txAccSpecsAux (read c d keys) ms sg seen xs)) =
      readAccsMem c rel (xs.zip (txAccSpecsAux c ms sg seen xs)) := by
  induction xs generalizing rel seen with
  | nil => rfl
  | cons m xs ih =>
    rw [image]
    let a := (txAccSpecsAux c ms sg seen [m]).head (by simp [txAccSpecsAux])
    have unfoldSpec : txAccSpecsAux c ms sg seen (m :: xs) =
        a :: txAccSpecsAux c ms sg (m.key :: seen) xs := rfl
    rw [unfoldSpec]
    simp only [List.map_cons, List.zip_cons_cons, readAccsMem, show (patch d keys a).stride = a.stride from rfl]
    split
    · rw [bytes]
      by_cases mem : m.key ∈ keys
      · exact slotOutside _ _ _ (free 0 (by simp) mem)
      · have eq : patch d keys a = a := by
          simp only [a, txAccSpecsAux, List.head_cons]
          cases findKeyIdx m.key seen.reverse <;> simp [patch, mem]
        rw [eq]
    · rename_i away
      rw [← image]
      apply ih
      intro i hi mem
      have hh := free (i + 1) (Nat.succ_lt_succ hi) mem
      rw [unfoldSpec, accOffsetNat] at hh
      omega

private theorem serialized (valid : AgaveTxBounds c ms sg ix) (d : Chain) (keys : List Pubkey)
    (pid : Pubkey) (x : Ptr)
    (off : ∀ i (hi : i < ms.length), ms[i].key ∈ keys →
      ¬ inSpan (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) 40 x)
    (full : ∀ i : Fin ms.length, (canonical (ix := ix) (sg := sg) valid pid).nonDup i = true) :
    (serializeTx (read c d keys) ms sg ix pid).mem x = (serializeTx c ms sg ix pid).mem x := by
  change serializeMem (read c d keys) ms sg ix pid x = serializeMem c ms sg ix pid x
  have same : readAccsMem (read c d keys) (x.toNat - ACC_MEM_LO.toNat - 8)
      (ms.zip (txAccSpecs (read c d keys) ms sg)) =
      readAccsMem c (x.toNat - ACC_MEM_LO.toNat - 8) (ms.zip (txAccSpecs c ms sg)) := by
    apply readOutside
    intro i hi mem
    let b := canonical (ix := ix) (sg := sg) valid pid
    have info := b.slot_info (full ⟨i, hi⟩)
    have wide : (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := info.2.1
    have at40 := ownerPtr_toNat_of_lt (a := b.slotPtr i) (by omega)
    have addr : (b.slotPtr i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) i :=
      (serializeTx_valid_input_of_bounds c ms sg ix pid valid).accPtr_toNat
        (by rw [txAccSpecs_length]; exact Nat.le_of_lt hi)
    have apart := off i hi mem
    change ¬ inSpan (AccountView.ownerPtr (b.slotPtr i)) 40 x at apart
    unfold inSpan at apart
    have fixed : (40 : UInt64).toNat = 40 := rfl
    change x.toNat - ACC_MEM_LO.toNat - 8 < accOffsetNat (txAccSpecs c ms sg) i + 40 ∨
      accOffsetNat (txAccSpecs c ms sg) i + 80 ≤ x.toNat - ACC_MEM_LO.toNat - 8
    omega
  unfold serializeMem
  rw [specs] at same
  simp only [specs, total, List.length_map, same]

private theorem equalBytes {m m' : Ptr → UInt8} {n : Nat} {p y : Ptr}
    (equal : memReadBytes m p n = memReadBytes m' p n) (lo : p.toNat ≤ y.toNat)
    (hi : y.toNat < p.toNat + n) : m y = m' y := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have eq := List.cons.inj equal
    by_cases h : p = y
    · subst y
      exact eq.1
    · have ne : p.toNat ≠ y.toNat := fun h' => h (UInt64.toNat_inj.mp h')
      have ylt := y.toNat_lt
      have step : (p + 1).toNat = p.toNat + 1 := by
        have one : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by omega), one]
      exact ih eq.2 (by omega) (by omega)

private theorem atHeader {s t : SvmState} {p x : Ptr}
    (space : p.toNat + 88 < 2 ^ 64)
    (owner : readPubkey s (AccountView.ownerPtr p) = readPubkey t (AccountView.ownerPtr p))
    (value : s.readU64 (p + ABI.accLamportsOffset) = t.readU64 (p + ABI.accLamportsOffset))
    (inside : inSpan (AccountView.ownerPtr p) 40 x) : s.mem x = t.mem x := by
  have start := ownerPtr_toNat_of_lt (a := p) (by omega)
  have off : ABI.accLamportsOffset.toNat = 72 := rfl
  have finish : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), off]
  have forty : (40 : UInt64).toNat = 40 := rfl
  unfold inSpan at inside
  by_cases low : x.toNat < p.toNat + 72
  · exact equalBytes (p := AccountView.ownerPtr p) (n := 32)
      (by rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, owner])
      inside.1 (by omega)
  · apply equalBytes (p := p + ABI.accLamportsOffset) (n := 8) _ (by omega) (by omega)
    rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes,
      memReadU64_eq_readU64, memReadU64_eq_readU64, value]

theorem sameFull (valid : AgaveTxBounds c ms sg ix) (d : Chain) (keys : List Pubkey)
    (pid : Pubkey) {i : Fin ms.length} (full : (canonical valid pid).nonDup i = true) :
    (canonical (bounds valid d keys) pid).nonDup i = true := by
  change (!((txAccSpecs (read c d keys) ms sg)[i.val]'(by rw [txAccSpecs_length]; exact i.isLt)).isDup) = true
  simp only [specs, List.getElem_map]
  exact full

theorem sameSlot (valid : AgaveTxBounds c ms sg ix) (d : Chain) (keys : List Pubkey)
    (pid : Pubkey) (i : Nat) :
    (canonical (bounds valid d keys) pid).slotPtr i = (canonical valid pid).slotPtr i := by
  unfold TxSlotBundle.slotPtr TxSlotBundle.specs
  rw [specs, address]

theorem memory (valid : AgaveTxBounds c ms sg ix) (pid : Pubkey)
    (full : ∀ i : Fin ms.length, (canonical valid pid).nonDup i = true)
    {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical valid pid).key i) = true)
    {s : SvmState}
    (mem : MemStackOr (canonical valid pid).sPre s
      (fun x => dirtyData (canonical valid pid) dirty x ∨ ∃ i ∈ dirty,
        inSpan (AccountView.ownerPtr ((canonical valid pid).slotPtr i.val)) 40 x)) :
    let keyList := dirty.map (canonical valid pid).key
    let b' := canonical (bounds valid (commitIx c ms sg s) keyList) pid
    MemStackOr b'.sPre s (dirtyData b' dirty) := by
  intro keyList b' x avoid
  let b := canonical valid pid
  let state := commitIx c ms sg s
  have clean : ¬ dirtyData b dirty x := by
    rintro ⟨i, listed, nd, hit⟩
    apply avoid
    refine Or.inr ⟨i, listed, sameFull valid state keyList pid nd, ?_⟩
    change inSpanNat (AccountView.dataPtr (b'.slotPtr i.val))
      (((read c state keyList).acctOrEmpty (b.key i)).data.size + ABI.maxPermittedDataIncrease.toNat) x
    rw [bytes, show b'.slotPtr i.val = b.slotPtr i.val from sameSlot valid state keyList pid i.val]
    exact hit
  by_cases inHeader : ∃ i ∈ dirty, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 40 x
  · obtain ⟨i, listed, inside⟩ := inHeader
    have member : b.key i ∈ keyList := List.mem_map.mpr ⟨i, listed, rfl⟩
    have current : state.accts (b.key i) = some (readChainAcctFromSlot s (b.key i)
        (b.slotPtr i.val) (b.acct i).executable) :=
      DslCreateRecord.commit_slot c ms sg s i.isLt (b.hNonDup i (full i)) (writable i listed)
    have stored : state.acctOrEmpty (b.key i) = readChainAcctFromSlot s (b.key i)
        (b.slotPtr i.val) (b.acct i).executable := by
      unfold Chain.acctOrEmpty
      rw [current]
    have header := b'.slot_info (sameFull valid state keyList pid (full i))
    have eq := sameSlot valid state keyList pid i.val
    have room := (b.slot_info (full i)).2.1
    refine atHeader (p := b.slotPtr i.val) (by omega) ?_ ?_ inside
    · have owner : readPubkey b'.sPre (AccountView.ownerPtr (b'.slotPtr i.val)) =
          ((read c state keyList).acctOrEmpty (b.key i)).owner := header.2.2.2.2.1
      change b'.slotPtr i.val = b.slotPtr i.val at eq
      rw [eq, account, if_pos member, stored] at owner
      exact owner.symm
    · have funds : b'.sPre.readU64 (b'.slotPtr i.val + ABI.accLamportsOffset) =
          ((read c state keyList).acctOrEmpty (b.key i)).lamports := header.2.2.2.2.2.1
      change b'.slotPtr i.val = b.slotPtr i.val at eq
      rw [eq, account, if_pos member, stored] at funds
      exact funds.symm
  · refine (mem x (fun h => h.elim (fun stack => avoid (.inl stack))
      (fun hit => hit.elim clean inHeader))).trans ?_
    apply Eq.symm
    apply serialized valid state keyList pid x _ full
    intro i hi member inside
    obtain ⟨j, listed, eq⟩ := List.mem_map.mp member
    have same : j.val = i := Classical.byContradiction fun ne =>
      txAccSpecs_nonDup_key_ne c ms sg j.isLt hi ne (b.hNonDup j (full j))
        (b.hNonDup ⟨i, hi⟩ (full ⟨i, hi⟩)) eq
    apply inHeader
    refine ⟨j, listed, ?_⟩
    rw [same]
    exact inside

theorem committed (c d : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (keys : List Pubkey)
    (canWrite : ∀ k ∈ keys, metaIsWritable ms k = true) (t : SvmState) :
    commitIx (read c d keys) ms sg t = commitIx c ms sg t := by
  have accounts : (commitIx (read c d keys) ms sg t).accts = (commitIx c ms sg t).accts := by
    funext k
    cases writable : metaIsWritable ms k with
    | false =>
      have absent : k ∉ keys := fun h => absurd (canWrite k h) (by rw [writable]; decide)
      rw [commitIx_readOnly_eq _ _ _ _ writable, commitIx_readOnly_eq _ _ _ _ writable]
      simp [read, absent]
    | true =>
      obtain ⟨i, hi, eq, nd, at_⟩ := DslCreateRecord.commitIx_writable_slot c ms sg t writable
      subst k
      have nd' : ((txAccSpecs (read c d keys) ms sg)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false := by
        simp only [specs, List.getElem_map]
        exact nd
      rw [DslCreateRecord.commit_slot _ _ _ _ hi nd' writable, at_, executable, specs, address]
  have ext : ∀ a b : Chain, a.accts = b.accts → a.slot = b.slot → a.epochStartTimestamp = b.epochStartTimestamp →
      a.epoch = b.epoch → a.leaderScheduleEpoch = b.leaderScheduleEpoch → a.unixTimestamp = b.unixTimestamp →
      a.rent = b.rent → a = b := by
    rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl
  exact ext _ _ accounts rfl rfl rfl rfl rfl rfl

theorem cursor {n : Nat} (valid : AgaveTxBounds c ms sg ix) (d : Chain) (keys : List Pubkey)
    (pid : Pubkey) (index : Fin n → Fin ms.length) :
    trailingCursor (canonical (bounds valid d keys) pid) index n =
      trailingCursor (canonical valid pid) index n := by
  simp only [trailingCursor, slotCursor, Cursor.fixed, TxBuilderAuto.ixSlice, TxSlotBundle.progIdPtr,
    TxSlotBundle.slotPtr, TxSlotBundle.specs, afterAccsPtr, specs, address, List.length_map]

end Readback

/-- A call after payments has the same semantics as a call immediately
    after the handler's writes. Its actual owner and lamport fields are
    recovered from the slot table, without any restriction on their values. -/
theorem selfCallRebased {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β}
    (sized : Handler.WellSized spec) (fixed : spec.target = .program)
    {v : α} {new : β} {slot : UInt64} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (full : ∀ i : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true) {dirty : List (Fin ms.length)}
    (writable : ∀ i ∈ dirty, metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key i) = true)
    {signer : Option (CallSigner (Fin n))} {s t : SvmState} {err : UInt64}
    (memory : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s
      (fun x => dirtyData (canonical (ix := ix) (sg := sg) bounds pid) dirty x ∨ ∃ i ∈ dirty,
        inSpan (AccountView.ownerPtr ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val)) 40 x))
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (privileges : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges)
    (lens : s.callerSlots = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlots)
    (clock : s.sysvars = c.sysvars)
    (listed : pubkeyToBytes pid ∈ s.linkedCalleeProgs)
    (run : invokeBoundExt spec.target spec.reserve spec.ixReserve
      ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).slot spec.progSlot)
      (spec.data v slot new) (spec.entries v slot new) signer
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) err s = .ok () t) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let accounts := (spec.entries v slot new).list.map fun e => (x.key e.1, e.2)
    AcceptedAll s.cpiHandler pid (spec.data v slot new).toBytes accounts pid []
      (commitIx c ms sg s) (commitIx c ms sg t) ∧
      ∀ k, (∀ signer, (k, true, signer) ∉ accounts) →
        (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k := by
  intro x accounts
  let b := canonical bounds pid
  let keys := dirty.map b.key
  let state := commitIx c ms sg s
  let valid := Readback.bounds bounds state keys
  let b' := canonical valid pid
  have keysWrite : ∀ k ∈ keys, metaIsWritable ms k = true := by
    intro k h
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp h
    exact writable i member
  have rebased : MemStackOr b'.sPre s (dirtyData b' dirty) :=
    Readback.memory bounds pid full writable memory
  have both := Readback.tables c state keys ms sg ix pid
  have right : s.callerSlotPrivileges = b'.sPre.callerSlotPrivileges := privileges.trans both.1.symm
  have slots : s.callerSlots = b'.sPre.callerSlots := lens.trans both.2.symm
  have current : s.sysvars = (Readback.read c state keys).sysvars := clock
  rw [← Readback.cursor bounds state keys pid (prefixIndex n count)] at run
  have proof := selfCall sized fixed (v := v) (new := new) (slot := slot)
    valid count unique writable rebased room right slots current listed run
  dsimp only at proof
  rw [Readback.committed c state ms sg keys keysWrite s,
      Readback.committed c state ms sg keys keysWrite t] at proof
  exact proof

end Percolator.Futarchy.GovernanceBridge
