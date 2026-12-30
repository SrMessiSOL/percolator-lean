import LeanSVM.Verify.CpiDefaultFrame
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.CpiLoopSpecs
import Percolator.Futarchy.Impl.ClaimTrade

/-! The classic SPL MintTo and Burn paths in the claim handler write only
    token data. Track the real slot pointers across the calls so native
    collateral can still update lamports in a separate transfer. -/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.ClaimToken
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query Percolator.Futarchy.Claims
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.MathSpecs

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private structure Clear (o : CpiAccountInfo) (x : Ptr) : Prop where
  fits : o.dataPtr.toNat + 10240 ≤ 2 ^ 64
  away : ¬ inSpanNat o.dataPtr 10240 x

private theorem Clear.part {o : CpiAccountInfo} {x : Ptr}
    (clear : Clear o x) (off : UInt64) (n : Nat) (small : off.toNat + n ≤ 10240)
    (pos : 0 < n) :
    (o.dataPtr + off).toNat + n ≤ 2 ^ 64 ∧ ¬ inSpanNat (o.dataPtr + off) n x := by
  obtain ⟨fits, away⟩ := clear
  unfold inSpanNat at away ⊢
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Clear.word {o : CpiAccountInfo} {x : Ptr} (clear : Clear o x)
    (m : Ptr → UInt8) (off v : UInt64) (small : off.toNat + 8 ≤ 10240) :
    memWriteU64 m (o.dataPtr + off) v x = m x := by
  have part := clear.part off 8 small (by decide)
  exact memWriteU64_outside m _ x v part.1 part.2

private theorem Clear.flag {o : CpiAccountInfo} {x : Ptr} (clear : Clear o x)
    (m : Ptr → UInt8) (off : UInt64) (v : UInt32) (small : off.toNat + 4 ≤ 10240) :
    memWriteU32 m (o.dataPtr + off) v x = m x := by
  have part := clear.part off 4 small (by decide)
  exact memWriteU32_outside m _ x v part.1 part.2

/-- Neither outcome opcode writes any header, including the length word.
    The burn may also update or clear the delegate allowance. -/
private theorem writes {mem : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (spl : isSplTokenV1Inv mem inv) (op : mem inv.dataPtr = 7 ∨ mem inv.dataPtr = 8)
    (clear : ∀ o, o ∈ inv.infos ∨ (∃ cs ∈ inv.callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      Clear o x) : (defaultCpiHandler mem inv).2 x = mem x := by
  obtain ⟨system, token⟩ := isSplTokenV1Inv_flags spl
  unfold defaultCpiHandler
  cases found : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
  have all : ∀ o ∈ resolved, Clear o x := by
    intro o member
    rcases LeanSVM.Compiler.RuntimeCpiPrivacy.resolveDefaultCpiInfos_mem found o member with
      passed | ⟨cs, slot, exec, _, _, rfl⟩
    · exact clear _ (.inl passed)
    · have recorded := clear cs.info (.inr ⟨cs, slot, exec, rfl⟩)
      exact ⟨recorded.fits, recorded.away⟩
  rcases resolved with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  all_goals
    rcases op with tag | tag
    all_goals
      dsimp only
      simp only [system, token, tag, Bool.false_eq_true, ↓reduceIte,
        show ((7 : UInt8) == 3) = false from rfl, show ((7 : UInt8) == 12) = false from rfl,
        show ((7 : UInt8) == 7) = true from rfl, show ((8 : UInt8) == 3) = false from rfl,
        show ((8 : UInt8) == 12) = false from rfl, show ((8 : UInt8) == 7) = false from rfl,
        show ((8 : UInt8) == 8) = true from rfl]
      try simp only [List.forall_mem_cons] at all
      repeat' split
      all_goals first
        | rfl
        | simp (disch := first | decide | exact all.1 | exact all.2.1) only [Clear.word, Clear.flag]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {s t : SvmState}

private theorem clearSlot {i j : Fin ms.length} (full : b.nonDup i = true)
    (named : b.nonDup j = true) {o : CpiAccountInfo} (data : o.dataPtr = b.dataPtr j.val)
    {x : Ptr} (inside : inSpan (b.slotPtr i.val) 88 x) : Clear o x := by
  have info := (b.slot_info named).2.1
  have gap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have start : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have width : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at inside
  constructor
  · rw [data, start]
    omega
  · unfold inSpanNat
    rw [data, start]
    by_cases same : i = j
    · subst j
      omega
    have apart := slotDisjoint same full named
    unfold SlotDisjoint at apart
    omega

/-- Every data pointer seen by the SPL model belongs to a serialized
    account. This also covers runtime lookup of recorded executables. -/
private theorem headerByte
    (every : ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
      false → b.nonDup j = true)
    {call : CpiCallArgs} {u w : SvmState} {program : AccountView} {data : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec w u call program data entries views)
    (named : ∀ a ∈ views, ∃ j : Fin ms.length, b.nonDup j = true ∧ a = b.slotPtr j.val)
    (lens : u.callerSlots = b.sPre.callerSlots)
    (policy : CpiPolicyNested pid u.cpiHandler)
    (key : readPubkey u (call.inv u).progKeyPtr = splTokenProgId)
    (tag : u.mem (call.inv u).dataPtr = 7 ∨ u.mem (call.inv u).dataPtr = 8)
    (signed : SignedCpiCallSpec call u t)
    {i : Fin ms.length} (full : b.nonDup i = true) {x : Ptr}
    (hit : inSpan (b.slotPtr i.val) 88 x) : t.mem x = u.mem x := by
  have spl := (isSplTokenV1Inv_iff_readPubkey u _).mpr key
  have model := policy.1 u.mem (call.inv u) (.inr ⟨spl, by
    rcases tag with op | op <;> rw [op] <;> decide⟩)
  rw [signed.writeback]
  split
  · unfold proposal
    rw [model]
    apply writes spl tag
    rintro o (listed | ⟨cs, member, _, rfl⟩)
    · rw [wire.infos] at listed
      obtain ⟨a, member, info, _⟩ := info_of_mem _ _ wire.infosEnd listed
      obtain ⟨j, nd, rfl⟩ := named a member
      apply clearSlot full nd _ hit
      exact congrArg CpiAccountInfo.dataPtr info
    · have table : (call.inv u).callerSlots = callerSlotsOfSpecs ACC_MEM_LO b.specs := lens.trans rfl
      rw [table] at member
      obtain ⟨j, hj, full_, rfl⟩ := mem_callerSlotsOfSpecs.mp member
      have inside : j < ms.length := (txAccSpecs_length c ms sg) ▸ hj
      exact clearSlot full (every ⟨j, inside⟩ full_) rfl hit
  · rfl

end Percolator.Futarchy.GovernanceBridge.ClaimToken
