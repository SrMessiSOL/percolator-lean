import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Futarchy.Impl.LiveTokens
import Percolator.Verify.FutarchyMarketFrames
import Percolator.Verify.FutarchyRewardFrames

/-!
# Payment frames for swaps across the three markets

The input side uses a signer, the output a PDA. Between the two a vault
may update token accounts. The output proof uses only flags, key and
length from the original headers and permits changes to owner and lamports.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.LivePayment
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.TxForward
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward LeanSVM.Verify.VerifiedCpiHandler
open Percolator.Futarchy.Live

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {s t : SvmState} {src dst : Fin ms.length}

def Lengths (b : TxSlotBundle c ms sg ix pid ms.length) (s : SvmState) : Prop :=
  ∀ i : Fin ms.length, ((txAccSpecs c ms sg)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (txAccSpecs_length c ms sg).symm)).isDup = false →
    s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size

theorem lengths {dirty : List (Fin ms.length)} (mem : MemStackOr b.sPre s (dirtyData b dirty)) : Lengths b s :=
  fun i nd => len_after_writes b mem i.isLt nd

theorem frame (effect : Payment.Effect b src dst s t) (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    (lens : Lengths b s) :
    RewardFrame (commitIx c ms sg s) (commitIx c ms sg t) ∧ Lengths b t := by
  have next : Lengths b t := by
    intro i nd
    by_cases x : src = i
    · subst i
      rw [effect.newSource, effect.source] <;> rfl
    by_cases z : dst = i
    · subst i
      rw [effect.newDest, effect.dest] <;> rfl
    have wide := (serializeTx_slot_info c ms sg ix pid b.hB i.isLt nd).2.1
    change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at wide
    have start : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    refine Eq.trans ?_ (lens i nd)
    refine readU64_eq_of_mem_agree (by omega) fun y hit => Payment.outside effect hs hd i.isLt nd
      (fun e => x (Fin.ext e)) (fun e => z (Fin.ext e)) ?_ ?_
    all_goals unfold inSpanNat at hit; omega
  refine ⟨?_, next⟩
  intro k
  have wallet {i : Fin ms.length} (full : b.nonDup i = true) (eq : k = b.key i)
      (size : (b.acct i).data.size = 165) :
      ((commitIx c ms sg t).acctOrEmpty k).data.size = ((commitIx c ms sg s).acctOrEmpty k).data.size ∧
      (GovernanceWidth ((commitIx c ms sg s).acctOrEmpty k) →
        (commitIx c ms sg t).acctOrEmpty k = (commitIx c ms sg s).acctOrEmpty k) := by
    subst k
    have token {u : SvmState} (len : Lengths b u) : ((commitIx c ms sg u).acctOrEmpty (b.key i)).data.size = 165 :=
      (Payment.tokenSize (t := u) full size (by rw [len i (b.hNonDup i full), size] <;> rfl)).2
    refine ⟨(token next).trans (token lens).symm, fun seen => False.elim ?_⟩
    unfold GovernanceWidth at seen
    rw [token lens] at seen
    exact absurd seen (by decide)
  by_cases a : k = b.key src
  · exact wallet hs a effect.source
  by_cases z : k = b.key dst
  · exact wallet hd z effect.dest
  have same : (commitIx c ms sg t).accts k = (commitIx c ms sg s).accts k := by
    refine commitIx_agree b.hB ?_ ?_
    · intro j hj key nd _ lo hi
      have apart (i : Fin ms.length) (diff : k ≠ b.key i) : i.val ≠ j := fun h => diff (by
        change k = (ms[i.val]'i.isLt).key
        subst h
        exact key.symm)
      rw [← key] at hi
      exact Payment.outside effect hs hd hj nd (apart _ a) (apart _ z) lo hi
    · intro j hj key nd
      rw [← key]
      exact lens ⟨j, hj⟩ nd
  unfold Chain.acctOrEmpty
  rw [same]
  exact ⟨rfl, fun _ => rfl⟩

/-- Select the slot before taking its account view. -/
def selected (market : UInt8) (spot yes no : Fin Swap.count) : Fin Swap.count :=
  if market == 0 then spot else if market == 1 then yes else no

def inDst (market : UInt8) := selected market Swap.inVault Swap.inPass Swap.inFail
def outSrc (market : UInt8) := selected market Swap.outVault Swap.outPass Swap.outFail

theorem listed (market : UInt8) (spot yes no : Fin Swap.count) :
    selected market spot yes no ∈ [spot, yes, no] := by
  unfold selected
  split
  · simp
  · split <;> simp

private def receive (market : UInt8) : SplTransferCall (Fin Swap.count) Swap.Payment UInt64 where
  tokProg := Swap.tokenProgram
  src := Swap.source
  mint := selected market Swap.inMint Swap.inPassMint Swap.inFailMint
  dst := inDst market
  auth := .signer Swap.trader
  amount := fun v _ => v.gross
  decimals := fun v => v.inDecimals
  programs := .classic

private def pay (market : UInt8) : SplTransferCall (Fin Swap.count) Swap.Payment UInt64 where
  tokProg := Swap.tokenProgram
  src := outSrc market
  mint := selected market Swap.outMint Swap.outPassMint Swap.outFailMint
  dst := Swap.dest
  auth := .pda Swap.authority Spot.vaultTag Swap.pool (fun v => v.bump)
  amount := fun _ out => out
  decimals := fun v => v.outDecimals
  programs := .classic

def views (p : Query.Cursor (Fin Swap.count)) :=
  Query.Cursor.fixed (id : AccountView → AccountView) p.ix p.pid

private theorem recvEq (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Swap.count → Fin ms.length)
    (v : Swap.Payment) (out : UInt64) :
    let p := trailingCursor b idx Swap.count
    (Swap.receiveInput p v.market).run v out (views p) = (receive v.market).run v out (slotCursor b idx) := by
  intro p
  unfold Swap.receiveInput Swap.venue receive inDst selected
  by_cases zero : (v.market == 0) = true
  · simp only [zero, ↓reduceIte] <;> rfl
  · by_cases one : (v.market == 1) = true <;> simp only [zero, one, ↓reduceIte] <;> rfl

private theorem payEq (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Swap.count → Fin ms.length)
    (v : Swap.Payment) (out : UInt64) :
    let p := trailingCursor b idx Swap.count
    (Swap.payOutput p v.market).run v out (views p) = (pay v.market).run v out (slotCursor b idx) := by
  intro p
  unfold Swap.payOutput Swap.venue pay outSrc selected
  by_cases zero : (v.market == 0) = true
  · simp only [zero, ↓reduceIte] <;> rfl
  · by_cases one : (v.market == 1) = true <;> simp only [zero, one, ↓reduceIte] <;> rfl

theorem output (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Swap.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) (inj : ∀ i j, idx i = idx j → i = j)
    {v : Swap.Payment} {out : UInt64} (policy : CpiPolicyNested pid s.cpiHandler)
    (lens : s.callerSlots = b.sPre.callerSlots)
    (hdr : ∀ i ∈ [outSrc v.market, Swap.dest, Swap.authority], Payment.Header b.sPre s (b.slotPtr (idx i).val))
    (low : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (Swap.payOutput (trailingCursor b idx Swap.count) v.market).run v out
      (views (trailingCursor b idx Swap.count)) s = .ok () t) :
    Payment.Effect b (idx (outSrc v.market)) (idx Swap.dest) s t := by
  rw [payEq b idx v out] at run
  have distinct : idx (outSrc v.market) ≠ idx Swap.dest := by
    intro eq
    have mem := listed v.market Swap.outVault Swap.outPass Swap.outFail
    change outSrc v.market ∈ [Swap.outVault, Swap.outPass, Swap.outFail] at mem
    rw [inj _ _ eq] at mem
    exact absurd mem (by decide)
  have bound : (pay v.market).auth.minStack ≤ STACK_MEM_LO.toNat + 1024 := by
    change 449 ≤ STACK_MEM_LO.toNat + 1024
    decide
  exact (Payment.performWith (pay v.market) rfl idx full distinct policy lens hdr (Nat.le_trans bound low) high run).1

/-- The CPI and all of its preparation preserve the invocation context. -/
private def Context (s t : SvmState) : Prop :=
  t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.sysvars = s.sysvars

private instance : Trans Context Context Context :=
  ⟨fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩⟩

open LeanSVM.Verify.ConstructivePdaTransferAuto in
private theorem inputContext (tok src mint dst auth amount : UInt64) (decimals : UInt8) :
    Keeps Context (CPI.tokenTransferChecked tok src mint dst auth amount decimals) := by
  have alloc (n : UInt64) : Keeps Context (stackAlloc n) := fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
  have load (p o : UInt64) : Keeps Context (loadU64 p o) := fun _ _ _ h => by
    obtain ⟨_, rfl⟩ := loadU64_ok_elim h
    exact ⟨rfl, rfl⟩
  have addr (p o : UInt64) : Keeps Context (inputAddr p o) := fun _ _ _ h => by
    obtain ⟨_, rfl⟩ := inputAddr_inv h
    exact ⟨rfl, rfl⟩
  have store8 (p o : UInt64) (v : UInt8) : Keeps Context (storeU8 p o v) :=
    fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
  have store64 (p o v : UInt64) : Keeps Context (storeU64 p o v) :=
    fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
  have putMeta (p a : UInt64) (w g : UInt8) : Keeps Context (CPI.writeMeta p a w g) :=
    fun _ _ _ h => by cases (writeMeta_ok h).2; exact ⟨rfl, rfl⟩
  have info (p a : UInt64) : Keeps Context (CPI.writeAccountInfo p a) :=
    fun _ _ _ h => by
      unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
      cases h
      exact ⟨rfl, rfl⟩
  have instruction (a b c d e f : UInt64) : Keeps Context (CPI.writeInstruction a b c d e f) :=
    fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩
  have step (args : CpiCallArgs) :
      Keeps Context (sysInvokeSignedC args.ixPtr args.infosPtr args.infosLen args.seedsPtr args.seedsLen >>= fun rc =>
        SolanaM.require (rc == 0) rc) := by
    intro u v t run
    cases v
    have call : CpiStep args 0 u t := cpi_require_rc0_elim (err := id) run
    have priv := (Keeps.sysInvokeSignedC _ _ _ _ _ _ _ _ call).1
    obtain ⟨_, slot, _, _, _, unix, rent, _⟩ := call.preserves_caller_meta
    exact ⟨priv, by simp only [SvmState.sysvars, slot, unix, rent]⟩
  change Keeps Context (do
    let a ← stackAlloc 32
    storeU64 a 0 src
    storeU64 a 8 mint
    storeU64 a 16 dst
    storeU64 a 24 auth
    mirrorExecTransferChecked tok a amount decimals 0)
  unfold mirrorExecTransferChecked
  exact (alloc _).bind fun _ =>
    (store64 _ _ _).bind fun _ => (store64 _ _ _).bind fun _ =>
    (store64 _ _ _).bind fun _ => (store64 _ _ _).bind fun _ =>
    (load _ _).bind fun _ => (addr _ _).bind fun _ =>
    (load _ _).bind fun _ => (addr _ _).bind fun _ =>
    (load _ _).bind fun _ => (addr _ _).bind fun _ =>
    (load _ _).bind fun _ => (addr _ _).bind fun _ =>
    (alloc _).bind fun buf =>
    (store8 _ _ _).bind fun _ => (store64 _ _ _).bind fun _ =>
    (store8 _ _ _).bind fun _ =>
    (putMeta _ _ _ _).bind fun _ => (putMeta _ _ _ _).bind fun _ =>
    (putMeta _ _ _ _).bind fun _ => (putMeta _ _ _ _).bind fun _ =>
    (info _ _).bind fun _ => (info _ _).bind fun _ =>
    (info _ _).bind fun _ => (info _ _).bind fun _ =>
    (instruction _ _ _ _ _ _).bind fun _ =>
    step ⟨buf, buf + 104, 4, 0, 0⟩

/-- The built-in transfer frame starts at account memory. Include the gap
    above the stack too, as required by the next bound invocation. -/
private theorem mirrorFrame {tok src mint dst auth amount a : UInt64} {dec : UInt8}
    (model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 →
      s.cpiHandler mem inv = defaultCpiHandler mem inv)
    (low : 344 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (a0 : s.readU64 a = src) (a1 : s.readU64 (a + 8) = mint) (a2 : s.readU64 (a + 16) = dst)
    (a3 : s.readU64 (a + 24) = auth)
    (ht : AccPtrOk tok) (token : accKey s tok = splTokenProgId)
    (hs : AccPtrOk src) (hd : AccPtrOk dst)
    (ws : src.toNat + 253 < 2 ^ 64) (wd : dst.toNat + 253 < 2 ^ 64)
    (ownS : OwnRecord s src) (ownD : OwnRecord s dst)
    (run : mirrorExecTransferChecked tok a amount dec 0 s = .ok () t) :
    ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ SplTransferFootprintGen src dst x → t.mem x = s.mem x := by
  obtain ⟨w, i0, i2, proposal, _, _, outside, above, _, _, _, _, _, _, _, _, _, data, length, op, _,
    infos, ⟨ptr, count, notNull, m0, m1, m2, m3⟩, ⟨slots, es, ed⟩, classic, _, accepted, back⟩ :=
    mirrorExecTransferChecked_base_of_model model rfl low high a0 a1 a2 a3 ht.1 (Nat.le_of_lt ht.2)
      token hs.1 hs.2 hd.1 hd.2 run
  let buf := s.stackSp - 344
  let inv := decodeCpiInvocation w.mem buf (buf + 104) 4 0 (if (0 : UInt64) == 0 then 0 else 1)
    w.callerProgramId w.txDataAllocated w.callerSlotPrivileges w.slot w.epochStartTimestamp w.epoch
    w.leaderScheduleEpoch w.unixTimestamp w.rent w.callerSlots
  have noS : cpiNoProgramRecord w.mem inv.callerSlots (AccountView.keyPtr src) := by
    change cpiNoProgramRecord w.mem w.callerSlots _
    rw [slots]
    exact ownS.noProgramRecord es (keyBytes_of_above hs.1 hs.2 above)
  have noD : cpiNoProgramRecord w.mem inv.callerSlots (AccountView.keyPtr dst) := by
    change cpiNoProgramRecord w.mem w.callerSlots _
    rw [slots]
    exact ownD.noProgramRecord ed (keyBytes_of_above hd.1 hd.2 above)
  obtain ⟨_, _, _, _, _, choice, _, _, _, _, _, _, found⟩ :=
    resolveDefaultCpiInfos_splTransferChecked_of_metas4 w.mem proposal inv _ _ _ _ classic
      (by rw [length]; decide) (by rw [data]; exact op) infos count notNull
      (by rw [ptr]; exact m0) (by rw [ptr]; exact m1) (by rw [ptr]; exact m2) (by rw [ptr]; exact m3)
      noS noD accepted
  have limit (p : AccountView) (wide : p.toNat + 253 < 2 ^ 64) :
      (p.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 ∧ (p + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    have d := dataPtr_toNat_of_lt (a := p) (by omega)
    have n64 : (64 : UInt64).toNat = 64 := rfl
    have d64 := u64_add_toNat_noWrap (a := p.dataPtr) (b := 64) (by omega)
    have n72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have l72 := u64_add_toNat_noWrap (a := p) (b := ABI.accLamportsOffset) (by omega)
    omega
  have ls := limit src ws
  have ld := limit dst wd
  intro x hi off
  have prepared : w.mem x = s.mem x := by
    apply outside
    have n : (344 : UInt64).toNat = 344 := rfl
    have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 344) (by omega)
    unfold inSpanNat
    omega
  have equal : proposal x = w.mem x := by
    rcases choice with rfl | rfl
    · have written := (defaultCpiHandler_splTransferChecked_general_frame w.mem proposal inv _ _ _ _ []
        classic (by rw [length]; decide) (by rw [data]; exact op) found accepted ls.1
        (show (AccountView.dataPtr src + 64).toNat + 8 ≤ 2 ^ 64 by omega) ls.2 ls.2).2.2
      refine written x (fun h => off (.inl h)) ?_ (fun h => off (.inr (.inr (.inl h))))
        (fun h => off (.inr (.inr (.inl h))))
      intro hit
      apply off
      left
      change inSpan (AccountView.dataPtr src + 64) 8 x at hit
      have n8 : (8 : UInt64).toNat = 8 := rfl
      have n65 : (65 : UInt64).toNat = 65 := rfl
      unfold inSpan at hit ⊢
      omega
    · have written := (defaultCpiHandler_splTransferChecked_general_frame w.mem proposal inv _ _ _ _ []
        classic (by rw [length]; decide) (by rw [data]; exact op) found accepted ls.1
        (show (AccountView.dataPtr dst + 64).toNat + 8 ≤ 2 ^ 64 by omega) ls.2 ld.2).2.2
      exact written x (fun h => off (.inl h)) (fun h => off (.inr (.inl h)))
        (fun h => off (.inr (.inr (.inl h)))) (fun h => off (.inr (.inr (.inr h))))
  rw [back, equal, ite_self]
  exact prepared

private theorem unsignedFrame {tok src mint dst auth amount : UInt64} {dec : UInt8}
    (model : ∀ mem inv, isSplTokenV1Inv mem inv → mem inv.dataPtr = 12 →
      s.cpiHandler mem inv = defaultCpiHandler mem inv)
    (low : 376 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ht : AccPtrOk tok) (token : accKey s tok = splTokenProgId)
    (hs : AccPtrOk src) (hd : AccPtrOk dst)
    (ws : src.toNat + 253 < 2 ^ 64) (wd : dst.toNat + 253 < 2 ^ 64)
    (ownS : OwnRecord s src) (ownD : OwnRecord s dst)
    (run : CPI.tokenTransferChecked tok src mint dst auth amount dec s = .ok () t) :
    ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ SplTransferFootprintGen src dst x → t.mem x = s.mem x := by
  change (do
    let a ← stackAlloc 32
    storeU64 a 0 src
    storeU64 a 8 mint
    storeU64 a 16 dst
    storeU64 a 24 auth
    mirrorExecTransferChecked tok a amount dec 0) s = .ok () t at run
  obtain ⟨a, u, alloc, body⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, bound, init⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) alloc
  obtain ⟨_, w1, p0, body⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp body
  obtain ⟨_, w2, p1, body⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp body
  obtain ⟨_, w3, p2, body⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp body
  obtain ⟨_, w, p3, exec⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp body
  have state : w = writePubkey u a ⟨src, mint, dst, auth⟩ := by
    rw [storeU64_ok_elim p3, storeU64_ok_elim p2, storeU64_ok_elim p1, storeU64_ok_elim p0, u64_add_0]
    rfl
  have data := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := auth) (s := u) (by omega)
  have keep (x : UInt64) (hi : STACK_MEM_HI.toNat ≤ x.toNat) : w.mem x = s.mem x := by
    rw [state, data.2.2.2.2 x (by unfold inSpanNat; omega), init]
  have above (x : UInt64) (hi : ACC_MEM_LO.toNat ≤ x.toNat) := keep x (Nat.le_trans (by decide) hi)
  have slots : w.callerSlots = s.callerSlots := by rw [state, init]; rfl
  have sp : w.stackSp = a := by rw [state, init]; rfl
  have effect := mirrorFrame (s := w) (t := t) (a := a)
    (tok := tok) (src := src) (mint := mint) (dst := dst) (auth := auth)
    (by rw [state, init]; exact model) (by rw [sp]; omega) (by rw [sp]; omega)
    (by rw [state]; exact data.1) (by rw [state]; exact data.2.1)
    (by rw [state]; exact data.2.2.1) (by rw [state]; exact data.2.2.2.1)
    ht ((key_eq_abv _ ht.1 ht.2 above).trans token) hs hd ws wd
    (ownRec_above ownS slots hs.1 hs.2 above) (ownRec_above ownD slots hd.1 hd.2 above) exec
  exact fun x hi off => (effect x hi off).trans (keep x hi)

/-- Enlarge the pre-existing dirty set by the two actual transfer slots. -/
theorem changed {dirty : List (Fin ms.length)}
    (effect : Payment.Effect b src dst s t) (hs : b.nonDup src = true) (hd : b.nonDup dst = true)
    (mem : MemStackOr b.sPre s (dirtyData b dirty))
    (kept : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) :
    MemStackOr b.sPre t (fun x => dirtyData b (src :: dst :: dirty) x ∨
      ∃ i ∈ src :: dst :: dirty, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 40 x) := by
  intro x off
  have hi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt (fun low => off (.inl low))
  have lam (i : Fin ms.length) (full : b.nonDup i = true) (member : i ∈ src :: dst :: dirty)
      (hit : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) : False := by
    apply off
    refine .inr (.inr ⟨i, member, ?_⟩)
    have wide := (b.slot_info full).2.1
    have l : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have o : (AccountView.ownerPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have n40 : (40 : UInt64).toNat = 40 := rfl
    have n8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hit ⊢
    omega
  refine (kept x hi ?_).trans (mem x ?_)
  · rintro (a | z | a | z)
    · exact off (.inr (.inl (in_dirtyData (off := 64) (size := 65) (by simp) hs (by rw [effect.source]; decide) a)))
    · exact off (.inr (.inl (in_dirtyData (off := 64) (size := 8) (by simp) hd (by rw [effect.dest]; decide) z)))
    · exact lam src hs (by simp) a
    · exact lam dst hd (by simp) z
  · rintro (low | ⟨i, member, full, hit⟩)
    · exact off (.inl low)
    · exact off (.inr (.inl ⟨i, List.Mem.tail _ (List.Mem.tail _ member), full, hit⟩))

theorem input (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Swap.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) (inj : ∀ i j, idx i = idx j → i = j)
    {v : Swap.Payment} {out : UInt64} {dirty : List (Fin ms.length)}
    (policy : CpiPolicyNested pid s.cpiHandler) (lens : s.callerSlots = b.sPre.callerSlots)
    (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (low : 376 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (Swap.receiveInput (trailingCursor b idx Swap.count) v.market).run v out
      (views (trailingCursor b idx Swap.count)) s = .ok () t) :
    Payment.Effect b (idx Swap.source) (idx (inDst v.market)) s t ∧
    t.cpiHandler = s.cpiHandler ∧ t.stackSp = s.stackSp - 376 ∧ t.callerSlots = s.callerSlots ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.sysvars = s.sysvars ∧ MemStackOr b.sPre t (fun x =>
      dirtyData b (idx Swap.source :: idx (inDst v.market) :: dirty) x ∨
      ∃ i ∈ idx Swap.source :: idx (inDst v.market) :: dirty, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 40 x) := by
  rw [recvEq b idx v out] at run
  have distinct : idx Swap.source ≠ idx (inDst v.market) := by
    intro eq
    have mem := listed v.market Swap.inVault Swap.inPass Swap.inFail
    change inDst v.market ∈ [Swap.inVault, Swap.inPass, Swap.inFail] at mem
    rw [← inj _ _ eq] at mem
    exact absurd mem (by decide)
  have hdr (i) := b.hdr_unchanged_of_inDirtyDataSlots memory (full i)
  obtain ⟨effect, handler, rest⟩ := Payment.perform (receive v.market) rfl idx full distinct policy lens
    (fun i _ => hdr i) low high (v := v) (u := out) run
  obtain ⟨sp, slots⟩ := rest Swap.trader rfl
  obtain ⟨allowed, exec⟩ := (receive v.market).run_ok_iff.mp run
  let p := slotCursor b idx
  have token : accKey s (p.slot Swap.tokenProgram) = splTokenProgId := by
    change (accKey s (p.slot Swap.tokenProgram) == splTokenProgId) = true at allowed
    exact eq_of_beq allowed
  change CPI.tokenTransferChecked (p.slot Swap.tokenProgram) (p.slot Swap.source)
    (p.slot (selected v.market Swap.inMint Swap.inPassMint Swap.inFailMint))
    (p.slot (inDst v.market)) (p.slot Swap.trader) v.gross v.inDecimals s = .ok () t at exec
  have context := inputContext _ _ _ _ _ _ _ _ _ _ exec
  have linked := (Payment.tablesUnsigned _ _ _ _ _ _ _ _ _ _ exec).1
  refine ⟨effect, handler, sp, slots, context.1, linked, context.2, changed effect (full _) (full _) memory ?_⟩
  have own (i) : OwnRecord s (p.slot i) := by
    refine (OwnRecord.of_bundle b (full i)).of_header lens (Nat.le_of_lt (slot_accPtrOk b (full i)).2)
      fun x lo hi _ => (hdr i x ?_).symm
    exact ⟨lo, hi⟩
  have wide (i) : (p.slot i).toNat + 253 < 2 ^ 64 := by
    have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have := (b.slot_info (full i)).2.1
    change (b.slotPtr (idx i).val).toNat + 253 < 2 ^ 64
    omega
  exact unsignedFrame (fun mem inv spl op => policy.1 mem inv (.inr ⟨spl, by rw [op]; decide⟩)) low high
    (slot_accPtrOk b (full Swap.tokenProgram)) token (slot_accPtrOk b (full Swap.source))
    (slot_accPtrOk b (full (inDst v.market))) (wide _) (wide _) (own _) (own _) exec

end Percolator.Futarchy.GovernanceBridge.LivePayment
