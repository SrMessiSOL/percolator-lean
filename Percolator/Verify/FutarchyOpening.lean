import Percolator.Verify.FutarchyUsedOnce
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Incentives.Proofs.Records

/-!
# The two opening rows of the Futarchy dispatcher

Read the actual zero-CPI writes at the committed chain. The rows have
different opcodes from token governance, but share its handlers. Reuse
their wire-layout theorems and account checks directly. The proposal view
also checks the byte used by Futarchy to make a failed decision final.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.Incentives Percolator.Futarchy.ProposalHistory
open Percolator.GovernanceModule (GovRealm GOV_REALM_MAGIC Proposed Opened proposeHandler openWord)
open Percolator.Governance.Audit (IsRealm realmAt)
open Percolator.Governance.Proofs.Propose (proposalWords realm_next propose_safe propose_bounded)
open Percolator.Governance.Proofs.OpenRealm (realmWords realm_all)

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall}

namespace Opening

/-- Facts directly about the accounts before and immediately after the instruction. -/
structure Change (pid : Pubkey) (c d : Chain) (k : Pubkey) (size : UInt64) (marker : UInt32)
    (fields : Contract.Words) : Prop where
  old : IsRecord (c.acctOrEmpty k) pid size marker
  live : (d.acctOrEmpty k).lamports ≠ 0
  owner : (d.acctOrEmpty k).owner = pid
  sizeEq : (d.acctOrEmpty k).data.size = size.toNat
  bytes : (d.acctOrEmpty k).data = afterWrites (c.acctOrEmpty k) fields

theorem changed {n : Nat} {x : Query.Inputs (Fin n)} {spec : AccountSpec (Fin n)}
    {i : Fin n} {size : UInt64} {marker : UInt32} {fields : Contract.Words}
    {ws : List (Pubkey × Contract.Words)}
    (bounds : AgaveTxBounds c ms sg ix) (saw : Saw x c ms sg ix pid)
    (sat : spec.Sat x i) (owned : spec.owner = .program) (sized : spec.exactSize = some size)
    (tag : spec.tag = some (0, marker)) (wrote : Wrote c d pid ws)
    (listed : (x.key i, fields) ∈ ws) :
    Change pid c d (x.key i) size marker fields := by
  obtain ⟨a, found, same, owner, live⟩ := saw.account sat owned
  have before : c.acctOrEmpty (x.key i) = a := (saw.acct i).symm.trans same
  have after : d.acctOrEmpty (x.key i) = { a with data := afterWrites a fields } := by
    have did : d.accts (x.key i) = some { a with data := afterWrites a fields } :=
      wrote.written _ listed a found
    simp only [Chain.acctOrEmpty, did]
  have small : a.data.size < 2 ^ 64 := by
    have member : x.key i ∈ (ms.take n).map TxAccMeta.key := by
      rw [saw.keys]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨entry, inList, key⟩ := List.mem_map.mp member
    have limit := bounds.2.1 entry (List.mem_of_mem_take inList)
    rw [key, before] at limit
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have eq : a.data.size = size.toNat := by
    have len := sat.exactSize size sized
    rw [same] at len
    rw [← len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have magic : byteArrayReadU32 a.data 0 = marker := by
    rw [← same]
    exact sat.tag 0 marker tag
  have kept : (afterWrites a fields).size = a.data.size :=
    ((Contract.words Pubkey.zero fields).metadata (fun _ => a) Pubkey.zero).2.2.2
  exact ⟨by rw [before]; exact ⟨live, owner, eq, magic⟩,
    by rw [after]; exact live, by rw [after]; exact owner,
    by rw [after]; exact kept.trans eq, by rw [after, before]⟩

theorem nextSame {k : Pubkey} (same : d.acctOrEmpty k = c.acctOrEmpty k) :
    (project pid d).next k = (project pid c).next k := by
  simp only [project, IsRealm, IsRecord, realmAt, same]
  split <;> rename_i h <;> simp [h]

theorem rowSame {k : Pubkey} (same : d.acctOrEmpty k = c.acctOrEmpty k) :
    (project pid d).row k = (project pid c).row k := by
  simp only [project, IsGovProposal, IsRecord, govProposalAt, same]
  split <;> rename_i h <;> simp [h]

theorem noRow {k : Pubkey} (h : (c.acctOrEmpty k).data.size = GovRealm.size.toNat) :
    (project pid c).row k = none := by
  have absent : ¬ IsGovProposal c pid k := fun prop =>
    absurd (h.symm.trans prop.2.2.1) (by decide)
  simp [project, absent]

theorem snapshot {slot : UInt64} {x : Query.Inputs (Fin 3)} {p : Proposed}
    (read : (proposeHandler slot).read.eval x = .ok p) :
    p.realm = x.key 0 ∧ p.number = (GovRealm.readBytes (x.acct 0).data).nextProposalId := by
  have fields : (proposeHandler slot).read.eval x = .ok p →
      p.realm = x.key 0 ∧ p.number = (GovRealm.readBytes (x.acct 0).data).nextProposalId := by
    dsl_unpack proposeHandler
    rintro ⟨_, _, _, ⟨⟩, _, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  exact fields read

abbrev issuedWords (p : Proposed) (o : Opened) :=
  proposalWords p.actionKind p.targetKind p.realm p.number p.targetKey p.receiptProgram
    p.newValue o.votingEnd p.supply

/-- Use the actual Incentives decoder, including the otherwise unused pad byte. -/
theorem decode (a : ChainAcct) (size : a.data.size = 144) (p : Proposed) (o : Opened) :
    GovProposal.readBytes (afterWrites a (issuedWords p o)) = opened p o := by
  have head : openWord p.actionKind p.targetKind =
      PROPOSAL.toUInt64 ||| (0 : UInt8).toUInt64 <<< 32 |||
      p.actionKind.toUInt64 <<< 40 ||| p.targetKind.toUInt64 <<< 48 ||| (0 : UInt8).toUInt64 <<< 56 := by
    change openWord p.actionKind p.targetKind = openWord p.actionKind p.targetKind ||| 0
    simp
  have equal : issuedWords p o = (GovProposal.init (opened p o)).words := by
    unfold issuedWords proposalWords
    rw [head]
    rfl
  rw [equal]
  exact GovProposal.readBytes_init a.data (opened p o) (by omega)

theorem ledgerExt {a b : Ledger} (n : ∀ k, a.next k = b.next k)
    (r : ∀ k, a.row k = b.row k) : a = b := by
  cases a
  cases b
  exact congr (congrArg Ledger.mk (funext n)) (funext r)

theorem openedRealm {r mint vault : Pubkey} {bump : UInt8} {period : UInt64}
    (live : Funded pid c)
    (w : Change pid c d r GovRealm.size 0 (realmWords bump mint vault period))
    (rest : ∀ k, k ≠ r → d.acctOrEmpty k = c.acctOrEmpty k) :
    Funded pid d ∧ project pid c = project pid d := by
  have was : ¬ IsRealm c pid r := fun h =>
    absurd (w.old.2.2.2.symm.trans h.2.2.2) (by decide)
  have now : (realmAt d r).nextProposalId = 0 := by
    unfold realmAt
    rw [w.bytes, realm_all _ w.old.2.2.1]
  constructor
  · intro k seen
    by_cases h : k = r
    · subst k
      exact w.live
    · rw [rest k h] at seen ⊢
      exact live k seen
  · apply ledgerExt
    · intro k
      by_cases h : k = r
      · subst k
        simp [project, was, now]
      · exact (nextSame (rest k h)).symm
    · intro k
      by_cases h : k = r
      · subst k
        exact (noRow w.old.2.2.1).trans (noRow w.sizeEq).symm
      · exact (rowSame (rest k h)).symm

theorem created {r k : Pubkey} {p : Proposed} {o : Opened} (live : Funded pid c)
    (bumped : Change pid c d r GovRealm.size GOV_REALM_MAGIC [(48, o.nextNumber)])
    (added : Change pid c d k GovProposal.size 0 (issuedWords p o))
    (realm : p.realm = r) (number : p.number = (realmAt c r).nextProposalId)
    (computed : ((proposeHandler c.slot).compute p c.slot).eval = .ok o)
    (rest : ∀ j, j ≠ r → j ≠ k → d.acctOrEmpty j = c.acctOrEmpty j) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have wasR : IsRealm c pid r := bumped.old
  have notP : ¬ IsGovProposal c pid k := fun h =>
    absurd (added.old.2.2.2.symm.trans h.2.2.2) (by decide)
  have fresh : (project pid c).row k = none := by simp [project, notP]
  have chosen : p.number = (project pid c).next p.realm := by
    rw [realm]
    simp [project, wasR, number]
  have changedRealm : realmAt d r = { realmAt c r with nextProposalId := o.nextNumber } := by
    unfold realmAt
    rw [bumped.bytes]
    exact realm_next _ bumped.old.2.2.1 _
  have nowR : IsRealm d pid r :=
    ⟨bumped.live, bumped.owner, bumped.sizeEq,
      (congrArg GovRealm.magic changedRealm).trans bumped.old.2.2.2⟩
  have now : govProposalAt d k = opened p o := by
    unfold govProposalAt
    rw [added.bytes]
    exact decode _ added.old.2.2.1 p o
  have nowP : IsGovProposal d pid k :=
    ⟨added.live, added.owner, added.sizeEq, congrArg GovProposal.magic now⟩
  have before : ¬ IsRealm c pid k := fun h =>
    absurd (added.old.2.2.1.symm.trans h.2.2.1) (by decide)
  have after : ¬ IsRealm d pid k := fun h =>
    absurd (added.sizeEq.symm.trans h.2.2.1) (by decide)
  constructor
  · intro j seen
    by_cases hr : j = r
    · subst j
      exact bumped.live
    by_cases hk : j = k
    · subst j
      exact added.live
    rw [rest j hr hk] at seen ⊢
    exact live j seen
  · have projected : project pid d = issue (project pid c) k p o := by
      apply ledgerExt
      · intro j
        change (project pid d).next j =
          if j = p.realm then o.nextNumber else (project pid c).next j
        rw [realm]
        by_cases eq : j = r
        · subst j
          simp [project, nowR, changedRealm]
        rw [ite_eq_right eq]
        by_cases here : j = k
        · subst j
          simp [project, before, after]
        exact nextSame (rest j eq here)
      · intro j
        change (project pid d).row j =
          if j = k then some (opened p o) else (project pid c).row j
        by_cases eq : j = k
        · subst j
          simp [project, nowP, now]
        rw [ite_eq_right eq]
        by_cases here : j = r
        · subst j
          exact (noRow bumped.sizeEq).trans (noRow bumped.old.2.2.1).symm
        exact rowSame (rest j here eq)
    rw [projected]
    exact .create fresh chosen computed

end Opening
open Opening

open Percolator.GovernanceModule in
/-- Opcode 20 starts a realm at zero, hence preserves the projected counter. -/
theorem projectOpenRealm (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.openRealm c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  have eq : Timed.openRealm =
      exactly 4 (Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased)
        Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [eq] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran
  obtain ⟨count, v, _, saw, _, sat, _, _, _, _, wrote⟩ := Handler.ran_pda_no_call OpenRealm.handler
    (fun _ => Percolator.Governance.Proofs.OpenRealm.safe _ _)
    (fun _ => Percolator.Governance.Proofs.OpenRealm.bounded _ _)
    (fun _ _ _ _ => rfl) bounds inner
  generalize trailingInputs c ms sg ix pid (prefixIndex 4 count) 4 = x at saw sat wrote
  change Wrote c d pid [(x.key 0,
    realmWords (OpenRealm.vaultAuthority.bump x) v.mint v.vault v.period)] at wrote
  have w := changed bounds saw (sat _ (List.Mem.head _)) rfl rfl rfl wrote (List.Mem.head _)
  exact openedRealm live w (fun k other => wrote.others k (by simp [other]))

open Percolator.GovernanceModule in
/-- Opcode 21 updates the checked realm counter and creates a fresh proposal. -/
theorem projectPropose (bounds : AgaveTxBounds c ms sg ix) (live : Funded pid c)
    (ran : RanCalling Timed.propose c ms sg ix pid d calls) :
    Funded pid d ∧ ProposalHistory.Step (project pid c) (project pid d) := by
  have eq : Timed.propose =
      exactly 3 (Handler.entry proposeHandler getClockSlot GErr.aliased) Err.invalidArgument :=
    funext fun _ => DslEvent.verifiedBody_eq _ _
  rw [eq] at ran
  obtain ⟨_, inner⟩ := RanCalling.exactly bounds ran
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, after, _⟩ := inner
  obtain ⟨count, p, o, _, saw, sat, read, computed, _, wrote⟩ := Handler.ran_no_call proposeHandler
    (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl) bounds same stack now none run
  rw [← after] at wrote
  generalize trailingInputs c ms sg ix pid (prefixIndex 3 count) 3 = x at saw sat read wrote
  change Wrote c d pid [(x.key 0, [(48, o.nextNumber)]), (x.key 1, issuedWords p o)] at wrote
  have r := changed bounds saw (sat _ (List.Mem.head _)) rfl rfl rfl wrote (List.Mem.head _)
  have added := changed bounds saw (sat _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl
    wrote (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨realm, number⟩ := snapshot read
  rw [saw.acct] at number
  exact created live r added realm number computed (fun j hr hk => wrote.others j (by simp [hr, hk]))

end Percolator.Futarchy.GovernanceBridge
