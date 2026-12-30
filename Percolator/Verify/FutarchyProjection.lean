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
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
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
    (same : ∀ j, d.accts j = e.accts j) :
    Funded pid d ∧ project pid c = project pid d := by
  refine preserveHidden live fun j => ?_
  by_cases hit : ∃ i, j = y.key (h.targets i)
  · obtain ⟨i, rfl⟩ := hit
    obtain ⟨p, mem, pos, owned, long⟩ := large i
    have size := Nat.lt_of_lt_of_le long (saw.held (sat p mem)).1
    obtain ⟨a, got, _⟩ := saw.account (sat p mem) owned
    rw [pos] at size got
    have old : c.acctOrEmpty (y.key (h.targets i)) = a := by simp only [Chain.acctOrEmpty, got]
    let words := (h.fields i v c.slot new).words
    have now : d.accts (y.key (h.targets i)) = some { a with data := afterWrites a words } :=
      (same _).trans (wrote.written _ (List.mem_ofFn.mpr ⟨i, rfl⟩) a got)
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
  exact largeWrites live large saw sat wrote same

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
  exact largeWrites live (large _) saw sat wrote same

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
def pendingRows : List UInt8 := [3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 24, 25, 26, 27, 28, 29]

/-- Only reachable, committed transactions on the outstanding rows
    need a non-interference argument for the proposal ledger. -/
def CpiFrames (gov : Deployment) : Prop :=
  ∀ {a b : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {trace : List CpiCall},
    Reached Timed.dispatch gov a → Funded gov.progId a →
    EntryStep gov a (.ours metas signers data trace) b → byteArrayRead data 0 ∈ pendingRows →
    Funded gov.progId b ∧ project gov.progId a = project gov.progId b

private theorem projectRow (row : UInt8 × (Ptr → SolanaM Unit)) (member : row ∈ Timed.rows)
    (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling row.2 c ms sg ix pid d calls)
    (rest : row.1 ∈ pendingRows → Funded pid d ∧ project pid c = project pid d) :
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
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (bindRow bounds live ran)
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (startRow bounds live ran)
  · exact quiet (releaseRow bounds live ran)
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (configureRow bounds live ran)
  · exact quiet (issueRow bounds live ran)
  · exact quiet (observeRow bounds live ran)
  · exact quiet (sealRow bounds live ran)
  · exact quiet (projectOpenRealm bounds live ran)
  · exact changed (projectPropose bounds live ran)
  · exact quiet (emptyRow bounds live ran)
  · exact quiet (initRow bounds live ran)
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))
  · exact quiet (rest (by decide))

/-- Exhaustive on the production table. Adding an opcode requires
    revisiting the proof, including the list of pending CPI cases. -/
theorem projectsCallsOfCpiFrames {gov : Deployment} (frame : CpiFrames gov) : ProjectsCalls gov := by
  intro a b metas signers data trace reached live step
  obtain ⟨bounds, ran⟩ := step.ranCalling
  have dispatch : Timed.dispatch = dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [reached.1, dispatch] at ran
  obtain ⟨_, handler, mem, executed⟩ := RanCalling.row bounds ran (by decide)
  exact projectRow (byteArrayRead data 0, handler) mem bounds live executed (frame reached live step)

end Percolator.Futarchy.GovernanceBridge
