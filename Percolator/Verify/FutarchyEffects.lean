import Percolator.Verify.FutarchyUsedOnce
import Percolator.Incentives.Proofs.Records
import Percolator.Futarchy.Proofs.DispatchArity
import LeanSVM.Verify.PromiseHandler

/-!
# Projecting production settlement and cancellation

Start with a successful execution of a production row. Read the committed
proposal using Incentives' own 144-byte decoder. The decision record can
change during settlement but cannot be a realm or proposal at its size.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch Percolator.Incentives Percolator.Futarchy.ProposalHistory
open Percolator.Governance.Audit (IsRealm realmAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {c d e : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall} {n : Nat} {x : Query.Inputs (Fin n)}

private theorem exactData (bounds : AgaveTxBounds c ms sg ix) (saw : Saw x c ms sg ix pid)
    {i : Fin n} {spec : AccountSpec (Fin n)} (sat : spec.Sat x i)
    {s : UInt64} (size : spec.exactSize = some s) : (x.acct i).data.size = s.toNat := by
  have listed : x.key i ∈ (ms.take n).map TxAccMeta.key := by
    rw [saw.keys]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨m, member, key⟩ := List.mem_map.mp listed
  have small : (x.acct i).data.size < 2 ^ 64 := by
    rw [saw.acct, ← key]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 m (List.mem_of_mem_take member))
  exact (UInt64.toNat_ofNat_of_lt' small).symm.trans (congrArg UInt64.toNat (sat.exactSize s size))

private theorem proposalAtKey (bounds : AgaveTxBounds c ms sg ix) (saw : Saw x c ms sg ix pid)
    {i : Fin n} {w : Bool} (sat : (proposalSpec w).Sat x i) :
    IsGovProposal c pid (x.key i) ∧ (project pid c).row (x.key i) = some (record x i) := by
  obtain ⟨a, _, eq, owner, lam⟩ := saw.account sat rfl
  have size := exactData bounds saw sat (s := GovProposal.size) rfl
  have tag := (saw.held sat).2.2 0 PROPOSAL rfl
  have old : c.acctOrEmpty (x.key i) = a := (saw.acct i).symm.trans eq
  have prop : IsGovProposal c pid (x.key i) := by
    unfold IsGovProposal
    refine ⟨old.symm ▸ lam, old.symm ▸ owner, ?_, tag⟩
    rw [← saw.acct]
    exact size
  refine ⟨prop, ?_⟩
  simp [project, prop, record, govProposalAt, saw.acct]

private theorem bytesWritten (saw : Saw x c ms sg ix pid)
    {i : Fin n} {spec : AccountSpec (Fin n)} (sat : spec.Sat x i) (own : spec.owner = .program)
    {ws : List (Pubkey × Contract.Words)} (wrote : Wrote c e pid ws)
    (same : ∀ k, d.accts k = e.accts k) {words : Contract.Words} (mem : (x.key i, words) ∈ ws) :
    d.acctOrEmpty (x.key i) =
      { x.acct i with data := DslLifecycle.applyWordsBytes (x.acct i).data words } := by
  obtain ⟨a, got, eq, _⟩ := saw.account sat own
  have now : d.accts (x.key i) = some { a with data := afterWrites a words } :=
    (same _).trans (wrote.written _ mem a got)
  simp only [Chain.acctOrEmpty, now, eq, TypedRecord.afterWrites_eq]

/-- One proposal changes. The second possible write has the size of a
    decision both before and after and is invisible to Incentives. -/
private theorem projectWrite {k : Pubkey} {p : GovProposal} (live : Funded pid c)
    (old : IsGovProposal c pid k) (new : IsGovProposal d pid k)
    (stored : govProposalAt d k = p)
    (other : ∀ j, j ≠ k → d.acctOrEmpty j = c.acctOrEmpty j ∨
      ((c.acctOrEmpty j).data.size = 160 ∧ (d.acctOrEmpty j).data.size = 160)) :
    Funded pid d ∧ project pid d = put (project pid c) k p := by
  classical
  have wrongSize {a : ChainAcct} (size : a.data.size = 160) :
      ¬ Visible pid a := by
    intro h
    rcases h.2 with ⟨len, _⟩ | ⟨len, _⟩
    · exact absurd (size.symm.trans len) (by decide)
    · exact absurd (size.symm.trans len) (by decide)
  have notRealm {s : Chain} (is : IsGovProposal s pid k) : ¬ IsRealm s pid k :=
    fun realm => absurd (is.2.2.1.symm.trans realm.2.2.1) (by decide)
  constructor
  · intro j seen
    by_cases eq : j = k
    · exact eq.symm ▸ new.1
    rcases other j eq with same | size
    · rw [same] at seen ⊢
      exact live j seen
    · exact absurd seen (wrongSize size.2)
  · unfold project put
    congr 1
    · funext j
      by_cases eq : j = k
      · subst j
        simp [notRealm old, notRealm new]
      rcases other j eq with same | ⟨a, b⟩
      · simp only [IsRealm, realmAt, same]
        split <;> rename_i h <;> simp [h]
      · have left : ¬ IsRealm c pid j := fun h => wrongSize a ⟨h.2.1, .inl h.2.2⟩
        have right : ¬ IsRealm d pid j := fun h => wrongSize b ⟨h.2.1, .inl h.2.2⟩
        simp [left, right]
    · funext j
      by_cases eq : j = k
      · subst j
        simp [new, stored]
      rcases other j eq with same | ⟨a, b⟩
      · simp only [ite_eq_right eq, IsGovProposal, govProposalAt, same]
        split <;> rename_i h <;> simp [h]
      · have left : ¬ IsGovProposal c pid j := fun h => wrongSize a ⟨h.2.1, .inr h.2.2⟩
        have right : ¬ IsGovProposal d pid j := fun h => wrongSize b ⟨h.2.1, .inr h.2.2⟩
        simp [eq, left, right]

private theorem storedProposal {i : Fin n} (saw : Saw x c ms sg ix pid)
    (old : IsGovProposal c pid (x.key i)) {ps : List GovProposal.Put}
    (written : d.acctOrEmpty (x.key i) =
      { x.acct i with data := DslLifecycle.applyWordsBytes (x.acct i).data (GovProposal.set ps).words })
    {p : GovProposal} (value : ps.foldl (fun a q => q.apply a) (record x i) = p)
    (tag : p.magic = PROPOSAL) :
    IsGovProposal d pid (x.key i) ∧ govProposalAt d (x.key i) = p := by
  have size : (x.acct i).data.size = 144 := by
    rw [saw.acct]
    exact old.2.2.1
  have decoded : govProposalAt d (x.key i) = p := by
    unfold govProposalAt
    rw [written]
    change GovProposal.readBytes (DslLifecycle.applyWordsBytes _ _) = _
    rw [GovProposal.readBytes_set _ _ (by omega)]
    exact value
  refine ⟨⟨?_, ?_, ?_, ?_⟩, decoded⟩
  · rw [written, saw.acct]
    exact old.1
  · rw [written, saw.acct]
    exact old.2.1
  · rw [written]
    exact (DslLifecycle.applyWordsBytes_size _ _).trans size
  · exact (congrArg GovProposal.magic decoded).trans tag

private theorem settleWrites (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    {y : Query.Inputs (Fin Settle.count)} (saw : Saw y c ms sg ix pid)
    (sat : ∀ p ∈ (settleHandler c.slot).specs, p.2.Sat y p.1)
    {v : ResultInput} {won : Bool} (read : (settleHandler c.slot).read.eval y = .ok v)
    (computed : ((settleHandler c.slot).compute v c.slot).eval = .ok won)
    (wrote : Wrote c e pid (List.ofFn fun i =>
      (y.key ((settleHandler c.slot).targets i), ((settleHandler c.slot).fields i v c.slot won).words)))
    (same : ∀ k, d.accts k = e.accts k) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have proposal : (proposalSpec true).Sat y Settle.proposal := sat _ (List.Mem.head _)
  have decision : (Decision.account {writable := true}).Sat y Settle.market :=
    sat _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨old, present⟩ := proposalAtKey bounds saw proposal
  have tag : (record y Settle.proposal).magic = PROPOSAL := by
    unfold record
    rw [saw.acct]
    exact old.2.2.2
  have written := bytesWritten saw proposal rfl wrote same
    (words := (GovProposal.set [.word0 PROPOSAL (if won then 1 else 0)
      v.kind v.targetKind (if won then 0 else 1)]).words) (List.mem_ofFn.mpr ⟨0, rfl⟩)
  obtain ⟨new, stored⟩ := storedProposal saw old
    (ps := [.word0 PROPOSAL (if won then 1 else 0) v.kind v.targetKind (if won then 0 else 1)])
    written (p := settled (record y Settle.proposal) v won) (by
      unfold settled
      rw [← tag]
      rfl) tag
  have frame : ∀ j, j ≠ y.key Settle.proposal → d.acctOrEmpty j = c.acctOrEmpty j ∨
      ((c.acctOrEmpty j).data.size = 160 ∧ (d.acctOrEmpty j).data.size = 160) := by
    intro j other
    by_cases hit : j = y.key Settle.market
    · subst j
      have size : (y.acct Settle.market).data.size = 160 :=
        exactData bounds saw decision (s := Decision.size) rfl
      have market := bytesWritten saw decision rfl wrote same
        (words := ((settleHandler c.slot).fields 1 v c.slot won).words) (List.mem_ofFn.mpr ⟨1, rfl⟩)
      right
      rw [← saw.acct, market]
      exact ⟨size, (DslLifecycle.applyWordsBytes_size _ _).trans size⟩
    left
    have unchanged : d.acctOrEmpty j = e.acctOrEmpty j := by
      simp only [Chain.acctOrEmpty, same]
    refine unchanged.trans (wrote.others j fun member => ?_)
    obtain ⟨_, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    have two : i = 0 ∨ i = 1 := by omega
    rcases two with rfl | rfl
    · exact other rfl
    · exact hit rfl
  obtain ⟨active, eq⟩ := projectWrite live old new stored frame
  rw [eq]
  exact ⟨active, .settle present read computed⟩

private theorem cancelWrites (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    {y : Query.Inputs (Fin Cancel.count)} (saw : Saw y c ms sg ix pid)
    (sat : ∀ p ∈ (cancelHandler c.slot).specs, p.2.Sat y p.1)
    {v : VetoInput} (read : (cancelHandler c.slot).read.eval y = .ok v)
    (computed : ((cancelHandler c.slot).compute v c.slot).eval = .ok ())
    (wrote : Wrote c e pid (List.ofFn fun i =>
      (y.key ((cancelHandler c.slot).targets i), ((cancelHandler c.slot).fields i v c.slot ()).words)))
    (same : ∀ k, d.accts k = e.accts k) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have veto : (proposalSpec false).Sat y Cancel.veto := sat _ (List.Mem.head _)
  have target : (proposalSpec true).Sat y Cancel.target := sat _ (List.Mem.tail _ (List.Mem.head _))
  have winner := (proposalAtKey bounds saw veto).2
  obtain ⟨old, present⟩ := proposalAtKey bounds saw target
  have tag : (record y Cancel.target).magic = PROPOSAL := by
    unfold record
    rw [saw.acct]
    exact old.2.2.2
  have written := bytesWritten saw target rfl wrote same
    (words := (GovProposal.set [.word0 PROPOSAL 2 v.kind v.targetKind 0]).words) (List.mem_ofFn.mpr ⟨0, rfl⟩)
  obtain ⟨new, stored⟩ := storedProposal saw old
    (ps := [.word0 PROPOSAL 2 v.kind v.targetKind 0])
    written (p := cancelled (record y Cancel.target) v) (by
      unfold cancelled
      rw [← tag]
      rfl) tag
  have frame : ∀ j, j ≠ y.key Cancel.target → d.acctOrEmpty j = c.acctOrEmpty j ∨
      ((c.acctOrEmpty j).data.size = 160 ∧ (d.acctOrEmpty j).data.size = 160) := by
    intro j other
    left
    have unchanged : d.acctOrEmpty j = e.acctOrEmpty j := by
      simp only [Chain.acctOrEmpty, same]
    refine unchanged.trans (wrote.others j fun member => ?_)
    obtain ⟨_, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact other rfl
  obtain ⟨active, eq⟩ := projectWrite live old new stored frame
  rw [eq]
  exact ⟨active, .veto winner present read computed⟩

/-- A successful execution of the actual settlement row creates exactly
    the model transition, including the sticky FAIL byte. -/
theorem projectSettle (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling settle c ms sg ix pid d calls) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have row : settle = exactly Settle.count
      (Handler.entry settleHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨safeBounds, safe, _, _⟩ := Proofs.accountBounds c.slot
  obtain ⟨_, _, _, _, _, _, saw, sat, read, computed, _, _, _, _, _, _, _, _, _, _, _,
    wrote, after, same, _, _⟩ := Handler.ran settleHandler safe safeBounds bounds inner (by decide)
  cases after
  exact settleWrites bounds live saw sat read computed wrote same

/-- Cancellation writes the target only. The winning veto is preserved. -/
theorem projectCancel (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling cancel c ms sg ix pid d calls) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have row : cancel = exactly Cancel.count
      (Handler.entry cancelHandler getClockSlot Err.invalidArgument) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [row] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran (by decide)
  obtain ⟨_, _, safeBounds, safe⟩ := Proofs.accountBounds c.slot
  obtain ⟨_, _, u, _, _, _, saw, sat, read, computed, _, _, _, _, _, _, _, _, _, _, _,
    wrote, after, same, _, _⟩ := Handler.ran cancelHandler safe safeBounds bounds inner (by decide)
  cases u
  cases after
  exact cancelWrites bounds live saw sat read computed wrote same

end Percolator.Futarchy.GovernanceBridge
