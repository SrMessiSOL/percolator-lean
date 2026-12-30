import Percolator.Verify.FutarchyMarketFramesRedeem
import Percolator.Verify.FutarchyClaimFrames
import Percolator.Verify.FutarchySeedFramesAward
import Percolator.Verify.FutarchySeedFramesRound
import Percolator.Verify.FutarchySeedFramesActivation
import Percolator.Verify.FutarchyMarketFrames
import Percolator.Verify.FutarchySeedFrames
import Percolator.Verify.FutarchySweeps
import Percolator.Verify.FutarchyBidFrames
import Percolator.Verify.FutarchyEffects
import Percolator.Verify.FutarchyOpening
import Percolator.Futarchy.Proofs.ClaimBounds
import Percolator.Futarchy.Proofs.SpotBounds
import Percolator.Futarchy.Proofs.Clock
import Percolator.Futarchy.Proofs.LP
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionHandlerCreate
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslAuto

/-!
# Projecting the combined dispatcher onto proposal history

The ordinary writes below target records larger than either governance
layout. Bound these writes using each production handler's account specs,
then split the actual dispatch table exhaustively. The outstanding premise
is limited to the rows with calls to other handlers or programs.
For a concrete execution, a finite check of just their writable keys
discharges that obligation using the actual committed account states.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslPdaExt Percolator.Incentives
open Percolator.Governance.Audit (IsRealm realmAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {c d e : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall} {n k : Nat} {len : UInt64} {α β : Type}

private theorem largeRecord {a : ChainAcct} (long : 144 < a.data.size) :
    ¬ Visible pid a := by
  intro h
  rcases h.2 with ⟨size, _⟩ | ⟨size, _⟩
  · rw [size] at long
    exact absurd long (by decide)
  · rw [size] at long
    exact absurd long (by decide)

/-- An account that cannot represent a realm or proposal either before or
    after an instruction contributes nothing to either projection. -/
private theorem preserveHidden (live : Funded pid c)
    (frame : ∀ j, d.acctOrEmpty j = c.acctOrEmpty j ∨
      (¬ Visible pid (c.acctOrEmpty j) ∧ ¬ Visible pid (d.acctOrEmpty j))) :
    Funded pid d ∧ project pid c = project pid d := by
  classical
  constructor
  · intro j seen
    rcases frame j with same | size
    · rw [same] at seen ⊢
      exact live j seen
    · exact absurd seen size.2
  · unfold project
    congr 1
    · funext j
      rcases frame j with same | ⟨a, b⟩
      · simp only [IsRealm, realmAt, same]
        split <;> rename_i h <;> simp [h]
      · have left : ¬ IsRealm c pid j := fun h => a ⟨h.2.1, .inl h.2.2⟩
        have right : ¬ IsRealm d pid j := fun h => b ⟨h.2.1, .inl h.2.2⟩
        simp [left, right]
    · funext j
      rcases frame j with same | ⟨a, b⟩
      · simp only [IsGovProposal, govProposalAt, same]
        split <;> rename_i h <;> simp [h]
      · have left : ¬ IsGovProposal c pid j := fun h => a ⟨h.2.1, .inr h.2.2⟩
        have right : ¬ IsGovProposal d pid j := fun h => b ⟨h.2.1, .inr h.2.2⟩
        simp [left, right]

private def LargeTargets (h : Handler k (Fin n) len α β) : Prop :=
  ∀ i, ∃ p ∈ h.specs, p.1 = h.targets i ∧ p.2.owner = .program ∧ 144 < p.2.minSize.toNat

private theorem largeWrites (live : Funded pid c) {y : Query.Inputs (Fin n)}
    {h : Handler k (Fin n) len α β} {v : α} {new : β} (large : LargeTargets h)
    (saw : Saw y c ms sg ix pid) (sat : ∀ p ∈ h.specs, p.2.Sat y p.1)
    (wrote : Wrote c e pid (List.ofFn fun i => (y.key (h.targets i), (h.fields i v c.slot new).words)))
    (frame : ∀ j, d.accts j = e.accts j ∨
      (144 < (c.acctOrEmpty j).data.size ∧ 144 < (d.acctOrEmpty j).data.size)) :
    Funded pid d ∧ project pid c = project pid d := by
  refine preserveHidden live fun j => ?_
  rcases (frame j).symm with ⟨left, right⟩ | same
  · exact .inr ⟨largeRecord left, largeRecord right⟩
  by_cases hit : ∃ i, j = y.key (h.targets i)
  · obtain ⟨i, rfl⟩ := hit
    obtain ⟨p, mem, pos, owned, long⟩ := large i
    have size := Nat.lt_of_lt_of_le long (saw.held (sat p mem)).1
    obtain ⟨a, got, _⟩ := saw.account (sat p mem) owned
    rw [pos] at size got
    have old : c.acctOrEmpty (y.key (h.targets i)) = a := by simp only [Chain.acctOrEmpty, got]
    let words := (h.fields i v c.slot new).words
    have now : d.accts (y.key (h.targets i)) = some { a with data := afterWrites a words } :=
      same.trans (wrote.written _ (List.mem_ofFn.mpr ⟨i, rfl⟩) a got)
    right
    rw [old] at size
    refine ⟨largeRecord (old.symm ▸ size), largeRecord ?_⟩
    simpa only [Chain.acctOrEmpty, now, TypedRecord.afterWrites_eq, DslLifecycle.applyWordsBytes_size] using size
  · left
    have unchanged : d.acctOrEmpty j = e.acctOrEmpty j := by simp only [Chain.acctOrEmpty, same]
    refine unchanged.trans (wrote.others j fun member => ?_)
    obtain ⟨_, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact hit ⟨i, rfl⟩

private def Quiet (h : Handler k (Fin n) len α β) : Prop :=
  ∀ v slot new p st, h.after v slot new p st = .ok () st

private theorem ordinary (h : UInt64 → Handler k (Fin n) len α β)
    (fits : n < 2 ^ 64) (safe : (h c.slot).toUpdateN.Bounded ∧ (h c.slot).toUpdateN.Safe)
    (large : LargeTargets (h c.slot)) (quiet : Quiet (h c.slot))
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling (exactly n (Handler.entry h getClockSlot Err.invalidArgument) Err.invalidArgument)
      c ms sg ix pid d calls) : Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran fits
  obtain ⟨_, _, _, _, _, _, saw, sat, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote,
    after, same, _, _⟩ := Handler.ran h safe.2 safe.1 bounds inner fits
  rw [quiet] at after
  cases after
  exact largeWrites live large saw sat wrote (fun j => .inl (same j))

private theorem signedRow (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β)
    {gate : PdaGate (Fin n)} {owned : gate.seeds.prog = .program}
    (fits : n < 2 ^ 64)
    (safe : ∀ sig, (h sig c.slot).toUpdateN.Bounded ∧ (h sig c.slot).toUpdateN.Safe)
    (large : ∀ sig, LargeTargets (h sig c.slot)) (quiet : ∀ sig, Quiet (h sig c.slot))
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling (exactly n (Handler.entryPda gate h Err.invalidArgument owned) Err.invalidArgument)
      c ms sg ix pid d calls) : Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran fits
  obtain ⟨_, _, _, _, _, _, saw, _, sat, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote,
    after, same, _, _, _⟩ := Handler.ran_pda h (fun s => (safe s).2) (fun s => (safe s).1) bounds inner fits
  rw [quiet] at after
  cases after
  exact largeWrites live (large _) saw sat wrote (fun j => .inl (same j))

/-- The pool is large. The two SPL token accounts preserve their exact
    sizes across the classic transfer. No replay premise is used. -/
theorem projectSweep (isQuote : Bool) (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling (if isQuote then Spot.collectQuote else Spot.collectBase) c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : (if isQuote then Spot.collectQuote else Spot.collectBase) =
      exactly Spot.Sweep.count
        (Handler.entryPda
          ((Spot.authorityOf Spot.Sweep.pool Spot.Sweep.authority).storedBump Spot.Sweep.pool Spot.Pool.bumpOff)
          (Spot.Sweep.handler isQuote) Err.invalidArgument) Err.invalidArgument := by
    cases isQuote
    · change Spot.collectBase = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
    · change Spot.collectQuote = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨count, v, new, b, before, done, saw, _, sat, _, _, _, at_, memory, low, _, _, _, policy,
    _, caller, privileges, lens, _, wrote, after, agree, _⟩ :=
    Handler.ran_pda (Spot.Sweep.handler isQuote)
      (fun s => (Proofs.spotSweepBounds isQuote s c.slot).2)
      (fun s => (Proofs.spotSweepBounds isQuote s c.slot).1) bounds inner (by decide)
  let idx := prefixIndex Spot.Sweep.count count
  have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have frame := sweepFrame b idx (fun i => (at_ i).1) inj memory low policy caller privileges lens
    (v := v) (new := new) after agree
  refine largeWrites live ?_ saw sat wrote frame
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

theorem projectSwap (buy : Bool) (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling (if buy then Spot.buy else Spot.sell) c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : (if buy then Spot.buy else Spot.sell) =
      exactly Spot.Swap.count
        (Handler.entryPda
          ((Spot.authorityOf Spot.Swap.pool Spot.Swap.authority).storedBump Spot.Swap.pool Spot.Pool.bumpOff)
          (Spot.Swap.handler buy) Err.invalidArgument) Err.invalidArgument := by
    cases buy
    · change Spot.sell = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
    · change Spot.buy = _
      exact funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨count, v, new, b, before, done, saw, _, sat, _, _, _, at_, memory, low, _, _, _, policy,
    _, _, _, lens, _, wrote, after, agree, _⟩ :=
    Handler.ran_pda (Spot.Swap.handler buy)
      (fun s => (Proofs.spotSwapBounds buy s c.slot).2)
      (fun s => (Proofs.spotSwapBounds buy s c.slot).1) bounds inner (by decide)
  let idx := prefixIndex Spot.Swap.count count
  have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
    have := congrArg Fin.val same
    exact this)
  have frame := swapFrame b idx (fun i => (at_ i).1) inj memory low policy lens
    (v := v) (new := new) after agree
  refine largeWrites live ?_ saw sat wrote frame
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem startRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.start c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Timed.start = exactly LP.Launch.count
      (Handler.entry Timed.startHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary Timed.startHandler (by decide)
    ⟨(Proofs.clockBounds c.slot).2.2.2.2.1, (Proofs.clockBounds c.slot).2.2.2.2.2.1⟩ ?_
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem releaseRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling LP.release c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : LP.release = exactly LP.Close.count
      (Handler.entry LP.closeHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary LP.closeHandler (by decide)
    (Proofs.lpBounds c.slot).2.2 ?_
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem configureRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.configure c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Timed.configure = exactly Timed.Configure.count
      (Handler.entry Timed.configureHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary Timed.configureHandler (by decide)
    ⟨(Proofs.clockBounds c.slot).1, (Proofs.clockBounds c.slot).2.1⟩ ?_
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem observeRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.observe c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Timed.observe = exactly Timed.Observe.count
      (Handler.entry Timed.sampleHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary Timed.sampleHandler (by decide)
    ⟨(Proofs.clockBounds c.slot).2.2.2.2.2.2.1, (Proofs.clockBounds c.slot).2.2.2.2.2.2.2.1⟩ ?_
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact fun _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem sealRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.sealDecision c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Timed.sealDecision = exactly Timed.Observe.count
      (Handler.entry Timed.sealHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary Timed.sealHandler (by decide)
    (Proofs.clockBounds c.slot).2.2.2.2.2.2.2.2 ?_
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact fun _ => ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl, by decide⟩

private theorem emptyRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Live.emptyClaim c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Live.emptyClaim = exactly Claims.Move.count
      (Handler.entry Live.Swap.emptyHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine ordinary Live.Swap.emptyHandler (by decide)
    ?safe (fun i => Fin.elim0 i)
    (fun _ _ _ _ _ => rfl) bounds live ran
  exact ⟨by dsl_bounded Live.Swap.emptyHandler c.slot, by dsl_safe Live.Swap.emptyHandler c.slot⟩

private theorem claimRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Claims.create c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Claims.create = exactly Claims.Init.count
      (Handler.entryPda (Claims.authorityOf Claims.Init.record Claims.Init.authority)
        Claims.initHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine signedRow Claims.initHandler (by decide) (fun sig => Proofs.claimInitBounds sig c.slot)
    ?_ (fun _ _ _ _ _ _ => rfl) bounds live ran
  exact fun _ _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem bindRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.bindPool c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.bindPool = exactly Seed.Bind.count
      (Handler.entryPda (Spot.authorityOf Seed.Bind.pool Seed.Bind.authority)
        Seed.bindHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine signedRow Seed.bindHandler (by decide) (fun sig => Proofs.spotBindBounds sig c.slot)
    ?_ (fun _ _ _ _ _ _ => rfl) bounds live ran
  intro sig i
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl
  · exact ⟨_, List.Mem.head _, rfl, rfl, by decide⟩
  · exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl, by decide⟩

private theorem initRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Seed.initAuction c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Seed.initAuction = exactly Percolator.Reward.Handlers.Setup.count
      (Handler.entryPda Percolator.Reward.Handlers.rewardAuthority
        Seed.setupHandler Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  refine signedRow Seed.setupHandler (by decide) ?_ ?_ (fun _ _ _ _ _ _ => rfl) bounds live ran
  · intro sig
    exact ⟨by dsl_bounded Seed.setupHandler sig c.slot, by dsl_safe Seed.setupHandler sig c.slot⟩
  · exact fun _ _ => ⟨_, List.Mem.head _, rfl, rfl, by decide⟩

private theorem emptyHidden {a : ChainAcct} (size : a.data.size = 0) :
    ¬ Visible pid a := by
  intro h
  rcases h.2 with ⟨len, _⟩ | ⟨len, _⟩
  · exact absurd (size.symm.trans len) (by decide)
  · exact absurd (size.symm.trans len) (by decide)

private theorem freshDecision {payer key : Pubkey} {contents : Contract.Words}
    (live : Funded pid c) (made : Created c d pid payer key Decision.size contents)
    (rest : WroteBut c d pid [] [payer, key]) :
    Funded pid d ∧ project pid c = project pid d := by
  refine preserveHidden live fun j => ?_
  by_cases target : j = key
  · subst j
    have size : 144 < (d.acctOrEmpty key).data.size := by
      have new : d.acctOrEmpty key = { c.acctOrEmpty key with
          owner := pid, lamports := (d.acctOrEmpty key).lamports,
          data := DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData Decision.size) contents } := by
        unfold Chain.acctOrEmpty
        rw [made.there]
        rfl
      have data := congrArg (fun a : ChainAcct => a.data) new
      change (d.acctOrEmpty key).data = DslLifecycle.applyWordsBytes _ _ at data
      rw [data, DslLifecycle.applyWordsBytes_size]
      decide
    exact .inr ⟨emptyHidden made.unused.2, largeRecord size⟩
  by_cases pays : j = payer
  · subst j
    by_cases short : (c.acctOrEmpty key).lamports.toNat < rentExemptMinBalance c.rent Decision.size.toNat
    · have before := made.payerEmpty short
      have after : (d.acctOrEmpty payer).data.size = 0 := by
        rw [made.payerKept]
        exact before
      exact .inr ⟨emptyHidden before, emptyHidden after⟩
    · have rent := made.rent
      have paid := made.paid
      have lam : (d.acctOrEmpty payer).lamports = (c.acctOrEmpty payer).lamports :=
        UInt64.toNat_inj.mp (by omega)
      left
      exact made.payerKept.trans (by rw [lam])
  exact .inl (rest.others j nofun (by simp [target, pays]))

private theorem issueRow (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.issue c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have row : Timed.issue = exactly Timed.Issue.count
      (Handler.createEntry Timed.createDecision Timed.issueHandler Err.invalidArgument) Err.invalidArgument :=
    congrArg (fun run => exactly Timed.Issue.count run Err.invalidArgument)
      (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨_, _, bounded, safe, _⟩ := Proofs.clockBounds c.slot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, created, _, rest⟩ :=
    Handler.ran_create Timed.issueHandler safe bounded bounds inner nofun (by decide) rfl
  exact freshDecision live created rest

/-- The remaining projection obligations are exactly these CPI rows. -/
def pendingRows : List UInt8 := [3, 4, 5, 13, 14, 15, 24, 28]

/-- Keep the independently proved transfers in the signed replay as regression controls. -/
def replayRows : List UInt8 := [7, 8, 9, 10, 25, 26, 27, 29] ++ pendingRows

/-- Only reachable, committed transactions on the outstanding rows
    need a non-interference argument for the proposal ledger. -/
def CpiFrames (gov : Deployment) : Prop :=
  ∀ {a b : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {trace : List CpiCall},
    Reached Timed.dispatch gov a → Funded gov.progId a →
    EntryStep gov a (.ours metas signers data trace) b → byteArrayRead data 0 ∈ pendingRows →
    Funded gov.progId b ∧ project gov.progId a = project gov.progId b

/-- Semantic alternatives for the unresolved calls. The general proof can
    take a committed frame or the more local facts used to derive one. -/
def Handoff (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (d : Chain) (calls : List CpiCall) : Prop :=
  if op == 3 || op == 4 || op == 5 then ClaimLinks c ms sg ix pid
  else if op == 13 || op == 14 then
    ∃ host, RedeemLink host pid c d ∧
      RanWith host (if op == 14 then LP.redeemQuote else LP.redeemBase) c ms sg ix pid d calls
  else if op == 24 then ¬ RoundSelfCall c ms sg ix pid
  else if op == 28 then ActivationQuoteLink c ms sg ix pid
  else False

def LinkedFrames (gov : Deployment) : Prop :=
  ∀ {a b : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {trace : List CpiCall},
    Reached Timed.dispatch gov a → Funded gov.progId a →
    EntryStep gov a (.ours metas signers data trace) b → byteArrayRead data 0 ∈ pendingRows →
    (Funded gov.progId b ∧ project gov.progId a = project gov.progId b) ∨
      Handoff (byteArrayRead data 0) a metas signers data gov.progId b trace

private theorem projectRow (row : UInt8 × (Ptr → SolanaM Unit)) (member : row ∈ Timed.rows)
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling row.2 c ms sg ix pid d calls)
    (rest : row.1 ∈ pendingRows → (Funded pid d ∧ project pid c = project pid d) ∨
      Handoff row.1 c ms sg ix pid d calls) :
    Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) := by
  have quiet : Funded pid d ∧ project pid c = project pid d →
      Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) :=
    fun h => ⟨h.1, .inl h.2⟩
  have changed : Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) →
      Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) :=
    fun h => ⟨h.1, .inr h.2⟩
  simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact changed (projectSettle bounds live ran)
  · exact changed (projectCancel bounds live ran)
  · exact quiet (claimRow bounds live ran)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · exact quiet (projectClaimSplit bounds live links ran)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · exact quiet (projectClaimMerge bounds live links ran)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · exact quiet (projectClaimRedeem bounds live links ran)
  · exact quiet (bindRow bounds live ran)
  · exact quiet (projectSwap false bounds live ran)
  · exact quiet (projectSwap true bounds live ran)
  · exact quiet (projectSweep false bounds live ran)
  · exact quiet (projectSweep true bounds live ran)
  · exact quiet (startRow bounds live ran)
  · exact quiet (releaseRow bounds live ran)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · change ∃ host, RedeemLink host pid c d ∧
        RanWith host LP.redeemBase c ms sg ix pid d calls at links
      obtain ⟨_, link, nested⟩ := links
      exact quiet (projectLpRedeem false bounds live link nested)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · change ∃ host, RedeemLink host pid c d ∧
        RanWith host LP.redeemQuote c ms sg ix pid d calls at links
      obtain ⟨_, link, nested⟩ := links
      exact quiet (projectLpRedeem true bounds live link nested)
  · exact quiet ((rest (by decide)).resolve_right (fun h => h))
  · exact quiet (configureRow bounds live ran)
  · exact quiet (issueRow bounds live ran)
  · exact quiet (observeRow bounds live ran)
  · exact quiet (sealRow bounds live ran)
  · exact quiet (projectOpenRealm bounds live ran)
  · exact changed (projectPropose bounds live ran)
  · exact quiet (emptyRow bounds live ran)
  · exact quiet (initRow bounds live ran)
  · rcases rest (by decide) with proven | external
    · exact quiet proven
    · exact quiet (projectRound bounds live ran fun self => False.elim (external self))
  · exact quiet (projectBid bounds live ran)
  · exact quiet (projectAward bounds live ran)
  · exact quiet (projectPayout bounds live ran)
  · rcases rest (by decide) with proven | links
    · exact quiet proven
    · exact quiet (projectActivation bounds live links ran)
  · exact quiet (projectAbandon bounds live ran)

/-- Exhaustive on the production table. Adding an opcode requires
    revisiting the proof, including the list of pending CPI cases. -/
theorem projectsCallsOfLinks {gov : Deployment} (frame : LinkedFrames gov) : ProjectsCalls gov := by
  intro a b metas signers data trace reached live step
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have dispatch : Timed.dispatch = dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [reached.1, dispatch] at ran
  obtain ⟨_, handler, mem, executed⟩ := RanCalling.row bounds ran (by decide)
  exact projectRow (byteArrayRead data 0, handler) mem bounds live executed (frame reached live step)

theorem projectsCallsOfCpiFrames {gov : Deployment} (frame : CpiFrames gov) : ProjectsCalls gov := by
  apply projectsCallsOfLinks
  intro _ _ _ _ _ _ reached live step row
  exact .inl (frame reached live step row)

/-- A CPI instruction's inputs and committed result. The equality to the
    real transaction is carried by RecordedStep, never supplied by a flag. -/
structure Snapshot where
  before : Chain
  metas : List TxAccMeta
  data : ByteArray
  after : Chain

/-- A new visible record is just as important as losing an old one.
    This conservative test rejects a writable governance record even if
    the call would have left it alone. -/
def hiddenPair (pid : Pubkey) (a b : ChainAcct) : Bool :=
  @decide (¬ Visible pid a ∧ ¬ Visible pid b) (by unfold Visible; infer_instance)

/-- Read only the writable keys in this instruction. If the same key is
    listed twice, a writable appearance is enough to trigger the check. -/
def checkSnapshot (pid : Pubkey) (s : Snapshot) : Bool :=
  s.metas.all fun m =>
    if m.isWritable then
      hiddenPair pid (s.before.acctOrEmpty m.key) (s.after.acctOrEmpty m.key)
    else true

/-- Executable certificate check. No enumeration of all possible account
    keys, deployments or transactions is needed. -/
def checkTrace (pid : Pubkey) (log : List Snapshot) : Bool :=
  log.all (checkSnapshot pid)

/-- An actual entry, accompanied on each outstanding opcode by the exact
    before/after snapshot in the checked trace. -/
def RecordedStep (gov : Deployment) (log : List Snapshot) (a : Chain) (op : TxEntry) (b : Chain) : Prop :=
  EntryStep gov a op b ∧
    match op with
    | .ours metas _ data _ => byteArrayRead data 0 ∈ pendingRows → ⟨a, metas, data, b⟩ ∈ log
    | .other _ => True

variable {gov inc : Deployment} {log : List Snapshot} {es : List TxEntry}

theorem checkSnapshot_sound (live : Funded gov.progId c)
    (step : EntryStep gov c (.ours ms sg ix calls) d)
    (ok : checkSnapshot gov.progId ⟨c, ms, ix, d⟩ = true) :
    Funded gov.progId d ∧ project gov.progId c = project gov.progId d := by
  refine preserveHidden live fun k => ?_
  cases w : metaIsWritable ms k with
  | false =>
    left
    cases step with
    | ours =>
      unfold Chain.acctOrEmpty
      rw [commitIx_readOnly_eq _ _ _ _ w]
  | true =>
    right
    simp only [metaIsWritable, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at w
    obtain ⟨m, mem, key, write⟩ := w
    unfold checkSnapshot at ok
    have checked := List.all_eq_true.mp ok m mem
    subst k
    simp only [write, ↓reduceIte, hiddenPair, decide_eq_true_eq] at checked
    exact checked

/-- All 30 opcodes of the deployed table, conditional only on the finite
    check for the outstanding CPI rows in this particular trace. -/
theorem projectsOnTrace (ok : checkTrace gov.progId log = true) :
    ProjectsOn gov (RecordedStep gov log) := by
  intro a b metas signers data trace reached live step
  obtain ⟨run, listed⟩ := step
  obtain ⟨bounds, ran⟩ := run.ranCalling
  have dispatch : Timed.dispatch = dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [reached.1, dispatch] at ran
  obtain ⟨_, handler, mem, executed⟩ := RanCalling.row bounds ran (by decide)
  refine projectRow (byteArrayRead data 0, handler) mem bounds live executed fun pending => ?_
  unfold checkTrace at ok
  exact .inl (checkSnapshot_sound live run (List.all_eq_true.mp ok _ (listed pending)))

/-- The trace must also cover the prefix from deployment. This prevents
    supplying an arbitrary starting ledger with reused proposal numbers. -/
def RecordedReach (gov : Deployment) (log : List Snapshot) (a : Chain) : Prop :=
  gov.entrypoint = Timed.dispatch ∧ gov.progId ≠ systemProgId ∧
  ∃ start past, StartsNew gov.progId start ∧ HistoryPath (RecordedStep gov log) start past a

private theorem forgetLog (path : HistoryPath (RecordedStep gov log) c es d) :
    HistoryPath (EntryStep gov) c es d := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih => exact .entry step.1 ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

private theorem extendLog (reached : RecordedReach gov log c)
    (path : HistoryPath (RecordedStep gov log) c es d) : RecordedReach gov log d := by
  obtain ⟨program, ne, start, _, fresh, before⟩ := reached
  exact ⟨program, ne, start, _, fresh, path_append before path⟩

/-- The original Incentives preservation contract on a checked history. -/
theorem keepsCheckedHistory (ok : checkTrace gov.progId log = true)
    (reached : RecordedReach gov log c) (path : HistoryPath (RecordedStep gov log) c es d) :
    GovernanceKeeps gov.progId c d := by
  obtain ⟨program, ne, a, _, fresh, before⟩ := reached
  have start : Reached Timed.dispatch gov a := ⟨program, ne, a, [], fresh, .nil _⟩
  have now : Reached Timed.dispatch gov c := ⟨program, ne, a, _, fresh, forgetLog before⟩
  have active : Funded gov.progId a := fun k seen => (fresh.unowned k seen.1).elim
  obtain ⟨live, prior⟩ := projectHistoryOn (gov := gov) (R := RecordedStep gov log)
    (fun step => step.1) (projectsOnTrace ok) start active before
  rw [startsBlank gov.progId a fresh] at prior
  exact keeps prior (projectHistoryOn (gov := gov) (R := RecordedStep gov log)
    (fun step => step.1) (projectsOnTrace ok) now live path).2

/-- Match JoinedStep while retaining the actual Futarchy call and its
    snapshot. The original JoinedStep erases these details on the
    Incentives side of a governance instruction. -/
inductive RecordedJoined (inc gov : Deployment) (log : List Snapshot) : Chain → TxEntry → Chain → Prop where
  | incentives {a b metas signers data trace} (run : EntryStep inc a (.ours metas signers data trace) b)
      (forGov : Strangers gov a b) : RecordedJoined inc gov log a (.ours metas signers data trace) b
  | governance {a b metas signers data trace} (run : RecordedStep gov log a (.ours metas signers data trace) b)
      (forInc : Strangers inc a b) : RecordedJoined inc gov log a (.other gov.progId) b
  | third {a b p} (forInc : Strangers inc a b) (forGov : Strangers gov a b) : RecordedJoined inc gov log a (.other p) b

private theorem logOthers (other : Strangers gov c d) :
    ∃ seen, HistoryPath (RecordedStep gov log) c seen d := by
  induction other with
  | nil => exact ⟨_, .nil _⟩
  | step run _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .entry (e := .other _) ⟨run, trivial⟩ tail⟩

private theorem splitRecorded {op : TxEntry} (step : RecordedJoined inc gov log c op d) :
    JoinedStep inc gov c op d ∧ ∃ seen, HistoryPath (RecordedStep gov log) c seen d := by
  cases step with
  | incentives run other => exact ⟨.incentives run other, logOthers other⟩
  | governance run other => exact ⟨.governance run.1 other, _, .entry run (.nil _)⟩
  | third other forGov => exact ⟨.third other forGov, logOthers forGov⟩

private theorem splitHistory (path : HistoryPath (RecordedJoined inc gov log) c es d) :
    HistoryPath (JoinedStep inc gov) c es d ∧ ∃ seen, HistoryPath (RecordedStep gov log) c seen d := by
  induction path with
  | nil => exact ⟨.nil _, _, .nil _⟩
  | entry step _ ih =>
    obtain ⟨run, _, start⟩ := splitRecorded step
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.entry run tail, _, path_append start rest⟩
  | reap _ ih =>
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.reap tail, _, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.time slot accts tail, _, .time slot accts rest⟩

private theorem governedChecked (ok : checkTrace gov.progId log = true)
    (reached : RecordedReach gov log c) (path : HistoryPath (RecordedJoined inc gov log) c es d) :
    HistoryPath (GovernedStep inc gov.progId) c es d := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨run, _, way⟩ := splitRecorded step
    refine .entry ⟨?_, keepsCheckedHistory ok reached way⟩ (ih (extendLog reached way))
    cases run with
    | incentives run _ => exact .inl run
    | governance _ other => exact .inr other
    | third other _ => exact .inr other
  | reap _ ih => exact .reap (ih (extendLog reached (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (extendLog reached (.time slot accts (.nil _))))

/-- At most one use in any checked execution. No global ProjectsCalls
    or CpiFrames premise. As for the original theorem, the two uses may
    have different kinds and intervening transactions may close records. -/
theorem proposalUsedOnceOnTrace (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (c₁ c₁' c₂ c₂' : Chain) (between : List TxEntry) (log : List Snapshot)
    (ok : checkTrace gov.progId log = true) (reached : Reached entry inc c₁)
    (onChain : RecordedReach gov log c₁)
    (use₁ : Uses inc gov cfg number c₁ c₁') (use₂ : Uses inc gov cfg number c₂ c₂')
    (path : HistoryPath (RecordedJoined inc gov log) c₁' between c₂) : False := by
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  have prior : ∃ seen, HistoryPath (RecordedStep gov log) c₁ seen c₁' := by
    cases step₁ with
    | incentives _ other => exact logOthers other
  obtain ⟨_, first⟩ := prior
  obtain ⟨joined, _, later⟩ := splitHistory path
  exact proposalUsedOnceOfKeeps inc gov cfg number c₁ c₁' c₂ c₂' between reached use₁ use₂ joined
    (keepsCheckedHistory ok onChain first)
    (keepsCheckedHistory ok onChain (path_append first later))
    (governedChecked ok (extendLog onChain first) path)

end Percolator.Futarchy.GovernanceBridge
