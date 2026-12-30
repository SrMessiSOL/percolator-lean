import Percolator.Verify.FutarchyLiveExchange
import Percolator.Verify.FutarchyDeployedHistory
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
then split the actual dispatch table exhaustively. Successful calls
to this program run the same dispatcher, as specified by lean-svm's
Deployed. No per-opcode frame or recorded snapshot is assumed.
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

private theorem projectRow (row : UInt8 × (Ptr → SolanaM Unit)) (member : row ∈ Timed.rows)
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    {host : VerifyCpiHandler} {linked : List (List UInt8)}
    (deployed : Deployed pid Timed.dispatch host linked)
    (run : RanLinked linked host row.2 c ms sg ix pid d calls) :
    Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) := by
  have quiet : Funded pid d ∧ project pid c = project pid d →
      Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) :=
    fun h => ⟨h.1, .inl h.2⟩
  have changed : Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) →
      Funded pid d ∧ (project pid c = project pid d ∨ ProposalHistory.Step (project pid c) (project pid d)) :=
    fun h => ⟨h.1, .inr h.2⟩
  have ran := run.ranWith.ranCalling
  simp only [Timed.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact changed (projectSettle bounds live ran)
  · exact changed (projectCancel bounds live ran)
  · exact quiet (claimRow bounds live ran)
  · exact quiet (projectClaimSplit bounds live ran)
  · exact quiet (projectClaimMerge bounds live ran)
  · exact quiet (projectClaimRedeem bounds live ran)
  · exact quiet (bindRow bounds live ran)
  · exact quiet (projectSwap false bounds live ran)
  · exact quiet (projectSwap true bounds live ran)
  · exact quiet (projectSweep false bounds live ran)
  · exact quiet (projectSweep true bounds live ran)
  · exact quiet (startRow bounds live ran)
  · exact quiet (releaseRow bounds live ran)
  · exact quiet (projectLpRedeem false bounds live deployed run)
  · exact quiet (projectLpRedeem true bounds live deployed run)
  · exact quiet (projectExchange bounds live deployed run)
  · exact quiet (configureRow bounds live ran)
  · exact quiet (issueRow bounds live ran)
  · exact quiet (observeRow bounds live ran)
  · exact quiet (sealRow bounds live ran)
  · exact quiet (projectOpenRealm bounds live ran)
  · exact changed (projectPropose bounds live ran)
  · exact quiet (projectRewardFrame live (emptyClaimFrame bounds ran))
  · exact quiet (initRow bounds live ran)
  · exact quiet (projectRoundDeployed bounds live deployed run.ranWith)
  · exact quiet (projectBid bounds live ran)
  · exact quiet (projectAward bounds live ran)
  · exact quiet (projectPayout bounds live ran)
  · exact quiet (projectActivation bounds live ran)
  · exact quiet (projectAbandon bounds live ran)

/-- Every production row, with the same deployment assumption for all of
    them. The proof cannot silently skip a new row. -/
theorem projectsOnDeployed {gov : Deployment} : ProjectsOn gov (DeployedStep gov) := by
  intro a b metas signers data trace reached live step
  obtain ⟨host, linked, deployed, bounds, ran⟩ := EntryStepWhere.ranLinked step
  rw [reached.1] at ran
  obtain ⟨_, handler, mem, executed⟩ := linkedRow bounds ran
  exact projectRow (byteArrayRead data 0, handler) mem bounds live deployed executed

/-- No two successful uses of the same proposal number, even for different
    actions. The deployment condition covers every governance step from the
    start, including the history before the first use. -/
theorem proposalUsedOnceDeployed (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (c₁ c₁' c₂ c₂' : Chain) (between : List TxEntry)
    (reached : Reached entry inc c₁) (onChain : DeployedReach gov c₁)
    (use₁ : Uses inc gov cfg number c₁ c₁') (use₂ : Uses inc gov cfg number c₂ c₂')
    (path : HistoryPath (DeployedJoined inc gov) c₁' between c₂) : False :=
  usedOnceOfProjection inc gov cfg number c₁ c₁' c₂ c₂' between projectsOnDeployed reached onChain use₁ use₂ path

/-- Independently replay signed transaction samples as regression controls. -/
def replayRows : List UInt8 := [7, 8, 9, 10, 25, 26, 27, 29, 3, 4, 5, 13, 14, 15, 24, 28]

/-- A CPI instruction's inputs and committed result. -/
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

variable {gov : Deployment}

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


end Percolator.Futarchy.GovernanceBridge
