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
    {call : CpiCallArgs} {u w : SvmState} {program : AccountView} {data : LeanSVM.ByteSlice}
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

/-- Slot frame shared by the two raw outcomes and the payment. -/
structure PairFrame (b : TxSlotBundle c ms sg ix pid ms.length)
    (src dst : Fin ms.length) (s t : SvmState) : Prop where
  length : ∀ i, b.nonDup i = true →
    t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)
  outside : ∀ i, b.nonDup i = true → src ≠ i → dst ≠ i →
    ∀ x : Ptr, (b.slotPtr i.val).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size → t.mem x = s.mem x

structure Effect (b : TxSlotBundle c ms sg ix pid ms.length)
    (src dst : Fin ms.length) (s t : SvmState) : Prop where
  frame : PairFrame b src dst s t
  headers : ∀ i, b.nonDup i = true → AccMemUnchanged s t (b.slotPtr i.val) 88
  lens : t.callerSlots = s.callerSlots
  handler : t.cpiHandler = s.cpiHandler
  stack : StackStep s t 432

theorem Effect.keep {src dst i : Fin ms.length} (step : Effect b src dst s t)
    (full : b.nonDup i = true) (pre : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    AccMemUnchanged b.sPre t (b.slotPtr i.val) 88 :=
  fun x hx => (pre x hx).trans (step.headers i full x hx)

private theorem headerLength {i : Fin ms.length} (full : b.nonDup i = true)
    (hdr : AccMemUnchanged s t (b.slotPtr i.val) 88) :
    t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
  have info := (b.slot_info full).2.1
  have k : ABI.accDataLenOffset.toNat = 80 := rfl
  have len : (88 : UInt64).toNat = 88 := rfl
  have start := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  refine readU64_eq_of_mem_agree (by omega) fun x hit => (hdr x ?_).symm
  unfold inSpanNat at hit
  unfold inSpan
  omega

abbrev AllSlots (b : TxSlotBundle c ms sg ix pid ms.length) : Prop :=
  ∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup =
    false → b.nonDup j = true

theorem raw (idx : Fin Move.count → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true)
    (every : AllSlots b) (a z auth : Fin Move.count) (op : UInt8) (amount : UInt64)
    (tag : op = 7 ∨ op = 8) (signer : Option (CallSigner (Fin Move.count)))
    (cost : (CallSigner.optReserve signer).toNat ≤ 160)
    (hdr : ∀ i ∈ [a, z, auth], AccMemUnchanged b.sPre s (b.slotPtr (idx i).val) 88)
    (policy : CpiPolicyNested pid s.cpiHandler) (lens : s.callerSlots = b.sPre.callerSlots)
    (low : STACK_MEM_LO.toNat + 432 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : invokeBoundExt (.const splTokenProgId) 256 16
      ((Query.trailingCursor b idx Move.count).slot Move.tokenProgram)
      (IxBytes.u8 op (IxBytes.u64 amount IxBytes.nil))
      (BoundEntries.cons a true false (BoundEntries.cons z true false
        (BoundEntries.cons auth false true BoundEntries.nil)))
      signer (Query.trailingCursor b idx Move.count) Err.incorrectProgramId s = .ok () t) :
    Effect b (idx a) (idx z) s t := by
  let p := Query.trailingCursor b idx Move.count
  let entries := BoundEntries.cons a true false (BoundEntries.cons z true false
    (BoundEntries.cons auth false true BoundEntries.nil))
  let packet := IxBytes.u8 op (IxBytes.u64 amount IxBytes.nil)
  let program := p.slot Move.tokenProgram
  change invokeBoundExt (.const splTokenProgId) 256 16 program packet entries signer p
    Err.incorrectProgramId s = .ok () t at run
  have al : (((16 : UInt64) + 7) &&& 0xfffffffffffffff8) = 16 := by decide
  have al' : (((256 : UInt64) + 7) &&& 0xfffffffffffffff8) = 256 := by decide
  have fits : packet.byteLen ≤ (16 : UInt64).toNat := by change 9 ≤ 16; decide
  have tableFits : 40 + 72 * entries.list.length ≤ (256 : UInt64).toNat := by
    change 40 + 72 * 3 ≤ 256
    decide
  have room : STACK_MEM_LO.toNat + (16 : UInt64).toNat + (CallSigner.optReserve signer).toNat +
      (256 : UInt64).toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    change STACK_MEM_LO.toNat + 16 + _ + 256 ≤ _ ∧ _
    omega
  have above (i : Fin Move.count) :
      ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 < 2 ^ 64 := by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have high' : s.stackSp.toNat ≤ ACC_MEM_LO.toNat := Nat.le_trans high (by decide)
  have target : ACC_MEM_LO.toNat ≤ program.toNat ∧ program.toNat + 88 < 2 ^ 64 := above _
  have start : (AccountView.keyPtr program).toNat = program.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have far : s.stackSp.toNat ≤ (AccountView.keyPtr program).toNat := by omega
  have end_ : (AccountView.keyPtr program).toNat + 32 ≤ 2 ^ 64 := by omega
  obtain ⟨groups, n, w, u, trace, sent, _, _, _, _, handler, _, kept, _, _, _, slots, _⟩ :=
    invokeBoundExt_spec_signer al fits al' tableFits room
      (fun e _ => ⟨(above e.1).1, Nat.le_of_lt (above e.1).2⟩) far end_ run
  have headers (i : Fin ms.length) (nd : b.nonDup i = true) :
      AccMemUnchanged s t (b.slotPtr i.val) 88 := by
    intro x hit
    have live := Nat.le_trans high' (Nat.le_trans (b.slot_info nd).1 hit.1)
    refine (kept x live).symm.trans (Eq.symm (headerByte every trace.wire ?_ (slots.trans lens)
      (by rw [handler]; exact policy) trace.targetEq ?_ trace.signed nd hit))
    · intro view mem
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨idx e.1, full e.1, rfl⟩
    · have first := congrArg List.head? sent
      rcases tag with rfl | rfl
      · exact .inl (Option.some.inj first)
      · exact .inr (Option.some.inj first)
  have stack : StackStep s t 432 := by
    obtain ⟨g, cnt, pre, step, sp, _⟩ := before_tables al fits room run
    have stackEnough : (256 : UInt64).toNat ≤ pre.stackSp.toNat ∧
        pre.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    obtain ⟨_, _, _, _, effect⟩ := invokeSigned_spec al' (by
      change 40 + 16 * 3 + 56 * 3 ≤ 256
      decide) stackEnough (by
        intro v h
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
        exact ⟨(above e.1).1, Nat.le_of_lt (above e.1).2⟩) step
    have spent := effect.stack
    unfold StackStep at spent ⊢
    have c16 : (16 : UInt64).toNat = 16 := rfl
    have c256 : (256 : UInt64).toNat = 256 := rfl
    omega
  obtain ⟨_, _, _, _, _, _, _, _, cpi⟩ := trace.signed.run.preserves_caller_meta
  refine ⟨⟨fun i nd => headerLength nd (headers i nd), ?_⟩, headers,
    (CallLinked.lens_of_step trace.signed.run).trans slots, cpi.trans handler, stack⟩
  intro j nd left right x lo hi
  have described {e} (member : e ∈ entries.list) :
      accKey s (p.slot e.1) = b.key (idx e.1) ∧
      (s.readU64 (p.slot e.1 + ABI.accDataLenOffset)).toNat = (b.acct (idx e.1)).data.size := by
    have seen : e.1 ∈ [a, z, auth] := List.mem_map_of_mem (f := Prod.fst) member
    have facts := b.slot_hdr_info_of_unchanged (full e.1) (hdr _ seen)
    refine ⟨facts.1, ?_⟩
    change (s.readU64 (b.slotPtr (idx e.1).val + ABI.accDataLenOffset)).toNat = _
    rw [facts.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
  have pad : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  refine call_keeps_readonly al fits al' tableFits room ?_ ⟨far, end_⟩ run
    (Nat.le_trans high' (Nat.le_trans (b.slot_info nd).1 lo)) ?_
  · intro e member
    rw [(described member).2, pad]
    exact ⟨(above e.1).1, (b.slot_info (full e.1)).2.1⟩
  · intro e member allowed
    obtain ⟨e', other, writable, same⟩ := allowed
    rw [(described member).1, (described other).1] at same
    have ne : idx e.1 ≠ j := by
      have eq : idx e'.1 = idx e.1 := by
        apply Fin.ext
        exact Classical.byContradiction fun diff => absurd same (txAccSpecs_nonDup_key_ne c ms sg
          (idx e'.1).isLt (idx e.1).isLt diff (b.hNonDup _ (full _)) (b.hNonDup _ (full _)))
      rw [← eq]
      change e' ∈ [(a, true, false), (z, true, false), (auth, false, true)] at other
      simp only [List.mem_cons, List.not_mem_nil, or_false] at other
      rcases other with rfl | rfl | rfl
      · exact left
      · exact right
      · cases writable
    have disj := slotDisjoint ne (full e.1) nd
    unfold SlotDisjoint at disj
    rw [(described member).2, pad]
    change x.toNat < (b.slotPtr (idx e.1).val).toNat + 40 ∨ (b.slotPtr (idx e.1).val).toNat + 88 +
      (b.acct (idx e.1)).data.size + ABI.maxPermittedDataIncrease.toNat ≤ x.toNat
    omega

end Percolator.Futarchy.GovernanceBridge.ClaimToken
