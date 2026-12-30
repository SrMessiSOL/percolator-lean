import Percolator.Verify.FutarchyGovernanceBridge
import Percolator.Incentives.Proofs.UsedOnce
import Percolator.FutarchyModule

/-!
# Using a Futarchy decision at most once in Incentives

Use the original `JoinedStep`, `Uses` and Incentives proofs. Include account
creation by strangers, reaping, time, all three actions and all intervening
instructions. The generic projection obligation concerns one successful
Futarchy instruction, including its CPIs. FutarchyProjection instantiates
the history proof for the deployed dispatcher. This file never
identifies Futarchy with the token-voting dispatch.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Futarchy.ProposalHistory
open Percolator.GovernanceModule (GovRealm GOV_REALM_MAGIC)
open Percolator.Governance.Audit (IsRealm realmAt)

/-- Only these two layouts contribute to the ledger. Include the full
    proposal bytes, since the FAIL indicator occupies a reserved byte. -/
def Visible (pid : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧
    ((a.data.size = GovRealm.size.toNat ∧ byteArrayReadU32 a.data 0 = GOV_REALM_MAGIC) ∨
     (a.data.size = GovProposal.size.toNat ∧ byteArrayReadU32 a.data 0 = PROPOSAL))

/-- No unfunded record can reappear when a stranger transfers lamports. -/
def Funded (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k, Visible pid (c.acctOrEmpty k) → (c.acctOrEmpty k).lamports ≠ 0

/-- The relation may include evidence from the execution under review.
    Even then, a call's effect concerns its entire committed state. -/
def ProjectsOn (gov : Deployment) (R : Chain → TxEntry → Chain → Prop) : Prop :=
  ∀ {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall},
    Reached Timed.dispatch gov c → Funded gov.progId c →
    R c (.ours ms sg ix calls) d →
    Funded gov.progId d ∧
      (project gov.progId c = project gov.progId d ∨ ProposalHistory.Step (project gov.progId c) (project gov.progId d))

/-- Unrestricted, including calls for which no trace has been checked. -/
def ProjectsCalls (gov : Deployment) : Prop := ProjectsOn gov (EntryStep gov)

private theorem realmVisible {pid k : Pubkey} {c : Chain} (is : IsRealm c pid k) :
    Visible pid (c.acctOrEmpty k) := ⟨is.2.1, .inl is.2.2⟩

private theorem propVisible {pid k : Pubkey} {c : Chain} (is : IsGovProposal c pid k) :
    Visible pid (c.acctOrEmpty k) := ⟨is.2.1, .inr is.2.2⟩

theorem preserveProjection {pid : Pubkey} {c d : Chain}
    (frame : ∀ k, Visible pid (c.acctOrEmpty k) ∨ Visible pid (d.acctOrEmpty k) →
      (c.acctOrEmpty k).lamports ≠ 0 ∧ (d.acctOrEmpty k).lamports ≠ 0 ∧
      (d.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (d.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    Funded pid d ∧ project pid c = project pid d := by
  classical
  refine ⟨fun k h => (frame k (.inr h)).2.1, ?_⟩
  unfold project
  congr 1
  · funext k
    by_cases seen : Visible pid (c.acctOrEmpty k) ∨ Visible pid (d.acctOrEmpty k)
    · obtain ⟨old, new, owner, data⟩ := frame k seen
      simp only [IsRealm, IsRecord, ne_eq, old, new, owner, data, realmAt]
    · have left : ¬ IsRealm c pid k := fun h => seen (.inl (realmVisible h))
      have right : ¬ IsRealm d pid k := fun h => seen (.inr (realmVisible h))
      simp [left, right]
  · funext k
    by_cases seen : Visible pid (c.acctOrEmpty k) ∨ Visible pid (d.acctOrEmpty k)
    · obtain ⟨old, new, owner, data⟩ := frame k seen
      simp only [IsGovProposal, IsRecord, ne_eq, old, new, owner, data, govProposalAt]
    · have left : ¬ IsGovProposal c pid k := fun h => seen (.inl (propVisible h))
      have right : ¬ IsGovProposal d pid k := fun h => seen (.inr (propVisible h))
      simp [left, right]

/-- The original Solana owner rule allows more lamports. A fresh assignment
    to Futarchy has zeroed data, so neither account marker can appear. -/
theorem stranger {gov : Deployment} {c d : Chain} {p : Pubkey} (ne : gov.progId ≠ systemProgId)
    (live : Funded gov.progId c) (step : EntryStep gov c (.other p) d) :
    Funded gov.progId d ∧ project gov.progId c = project gov.progId d := by
  cases step with
  | other notOurs rules _ =>
    apply preserveProjection
    intro k seen
    by_cases mine : (c.acctOrEmpty k).owner = gov.progId
    · cases had : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, had] at mine
        exact absurd mine.symm ne
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        rw [old] at mine
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun h => notOurs (h.symm.trans mine)
        have new : d.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        have was : Visible gov.progId (c.acctOrEmpty k) := by
          rw [old, new] at seen
          rw [old]
          exact seen.elim id fun h => h
        have before := live k was
        rw [old] at before
        rw [old, new]
        refine ⟨before, ?_, rfl, rfl⟩
        intro zero
        have none_ : lam.toNat = 0 := congrArg UInt64.toNat zero
        exact before (UInt64.toNat_inj.mp (Nat.le_zero.mp (none_ ▸ more)))
    · have now := seen.resolve_left fun was => mine was.1
      cases get : d.accts k with
      | none =>
        have owner := now.1
        simp only [Chain.acctOrEmpty, get] at owner
        exact absurd owner.symm ne
      | some a =>
        have new : d.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [new] at now
        have zeros := rules.assignZeroInit gov.progId k a (fun same => notOurs same.symm) (by
          cases had : c.accts k with
          | none => exact .inl rfl
          | some b =>
            refine .inr ⟨b, rfl, ?_⟩
            simpa only [Chain.acctOrEmpty, had] using mine) get now.1
        have long : 4 ≤ a.data.size := by
          rcases now.2 with ⟨size, _⟩ | ⟨size, _⟩ <;> rw [size] <;> decide
        have blankTag : byteArrayReadU32 a.data 0 = 0 := by
          unfold byteArrayReadU32
          simp only [zeros 0 (by omega), zeros 1 (by omega), zeros 2 (by omega), zeros 3 (by omega), Nat.zero_add]
          rfl
        rcases now.2 with ⟨_, magic⟩ | ⟨_, magic⟩
        · exact absurd (blankTag.symm.trans magic) (by decide)
        · exact absurd (blankTag.symm.trans magic) (by decide)

private theorem reaped {pid : Pubkey} {c : Chain} (live : Funded pid c) :
    Funded pid (reapZeroLamportAccounts c) ∧ project pid c = project pid (reapZeroLamportAccounts c) := by
  apply preserveProjection
  intro k seen
  have old : Visible pid (c.acctOrEmpty k) := by
    rcases seen with h | h
    · exact h
    · cases get : (reapZeroLamportAccounts c).accts k with
      | none =>
        have empty : ((reapZeroLamportAccounts c).acctOrEmpty k).data.size = 0 := by
          simp only [Chain.acctOrEmpty, get]
          rfl
        rcases h.2 with ⟨size, _⟩ | ⟨size, _⟩
        · exact absurd (empty.symm.trans size) (by decide)
        · exact absurd (empty.symm.trans size) (by decide)
      | some a =>
        have had := (reapZeroLamportAccounts_accts_some.mp get).1
        simpa only [Chain.acctOrEmpty, get, had] using h
  have full := live k old
  cases had : c.accts k with
  | none => exact absurd (by simp only [Chain.acctOrEmpty, had]) full
  | some a =>
    have was : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, was ▸ full⟩
    have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
      simp only [Chain.acctOrEmpty, kept, had]
    rw [same]
    exact ⟨full, full, rfl, rfl⟩

private theorem appendPath {s t u : Ledger} (a : Path s t) (b : Path t u) : Path s u := by
  induction b with
  | nil => exact a
  | more _ step ih => exact .more ih step

private theorem reachedLater {gov : Deployment} {c d : Chain} {es : List TxEntry}
    (reached : Reached Timed.dispatch gov c) (path : HistoryPath (EntryStep gov) c es d) :
    Reached Timed.dispatch gov d := by
  obtain ⟨program, ne, c₀, _, fresh, before⟩ := reached
  exact ⟨program, ne, c₀, _, fresh, path_append before path⟩

/-- Lift the local call effect over full entry histories, including time
    steps, removal of empty accounts and arbitrary calls to other programs. -/
theorem projectHistoryOn {gov : Deployment} {c d : Chain} {es : List TxEntry}
    {R : Chain → TxEntry → Chain → Prop}
    (real : ∀ {a b : Chain} {e : TxEntry}, R a e b → EntryStep gov a e b)
    (calls : ProjectsOn gov R) (reached : Reached Timed.dispatch gov c)
    (live : Funded gov.progId c) (path : HistoryPath R c es d) :
    Funded gov.progId d ∧ Path (project gov.progId c) (project gov.progId d) := by
  induction path with
  | nil => exact ⟨live, .nil⟩
  | @entry a b _ e _ step _ ih =>
    have later := reachedLater reached (.entry (real step) (.nil _))
    cases e with
    | ours ms sg ix log =>
      obtain ⟨active, change⟩ := calls reached live step
      obtain ⟨last, rest⟩ := ih later active
      refine ⟨last, ?_⟩
      rcases change with same | moved
      · rw [same]
        exact rest
      · exact appendPath (.more .nil moved) rest
    | other p =>
      obtain ⟨active, same⟩ := stranger reached.2.1 live (real step)
      rw [same]
      exact ih later active
  | reap _ ih =>
    obtain ⟨active, same⟩ := reaped live
    rw [same]
    exact ih (reachedLater reached (.reap (.nil _))) active
  | @time a b _ _ slot accts _ ih =>
    have after : ∀ k, b.acctOrEmpty k = a.acctOrEmpty k := by
      intro k
      simp only [Chain.acctOrEmpty, accts]
    have frame : Funded gov.progId b ∧ project gov.progId a = project gov.progId b := by
      apply preserveProjection
      intro k seen
      rw [after] at seen ⊢
      have paid := live k (seen.elim id id)
      exact ⟨paid, paid, rfl, rfl⟩
    rw [frame.2]
    exact ih (reachedLater reached (.time slot accts (.nil _))) frame.1

theorem projectHistory {gov : Deployment} {c d : Chain} {es : List TxEntry}
    (calls : ProjectsCalls gov) (reached : Reached Timed.dispatch gov c)
    (live : Funded gov.progId c) (path : HistoryPath (EntryStep gov) c es d) :
    Funded gov.progId d ∧ Path (project gov.progId c) (project gov.progId d) :=
  projectHistoryOn (R := EntryStep gov) (fun h => h) calls reached live path

/-- A reachable Futarchy deployment satisfies the original Incentives
    contract across any path whenever its own call effects are proved. -/
theorem keepsHistory {gov : Deployment} {c d : Chain} {es : List TxEntry}
    (calls : ProjectsCalls gov) (reached : Reached Timed.dispatch gov c)
    (path : HistoryPath (EntryStep gov) c es d) :
    GovernanceKeeps gov.progId c d := by
  obtain ⟨program, ne, c₀, _, fresh, before⟩ := reached
  have start : Reached Timed.dispatch gov c₀ := ⟨program, ne, c₀, [], fresh, .nil _⟩
  have active : Funded gov.progId c₀ := fun k seen => (fresh.unowned k seen.1).elim
  obtain ⟨live, prior⟩ := projectHistory calls start active before
  rw [startsBlank gov.progId c₀ fresh] at prior
  exact keeps prior (projectHistory calls (reachedLater start before) live path).2

private theorem governedHistory {inc gov : Deployment} {c d : Chain} {es : List TxEntry}
    (calls : ProjectsCalls gov) (reached : Reached Timed.dispatch gov c)
    (path : HistoryPath (JoinedStep inc gov) c es d) :
    HistoryPath (GovernedStep inc gov.progId) c es d := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨_, way⟩ := step.governanceSees
    refine .entry ⟨?_, keepsHistory calls reached way⟩ (ih (reachedLater reached way))
    cases step with
    | incentives run _ => exact .inl run
    | governance _ other => exact .inr other
    | third other _ => exact .inr other
  | reap _ ih => exact .reap (ih (reachedLater reached (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (reachedLater reached (.time slot accts (.nil _))))

/-- The unchanged distributor schedule pins the realm, so the proposal
    number still names exactly the same key, kind and voting deadline. -/
private theorem sameAction {inc gov : Deployment} {cfg : Pubkey} {number : UInt64} {kind₁ kind₂ : UInt8}
    {c d : Chain} {p q : Pubkey} {es : List TxEntry}
    (reached : Reached entry inc c) (kept : GovernanceKeeps gov.progId c d)
    (path : HistoryPath (JoinedStep inc gov) c es d)
    (first : Used inc gov cfg number kind₁ c p) (second : Used inc gov cfg number kind₂ d q) :
    q = p ∧ kind₂ = kind₁ ∧ (govProposalAt d q).votingEndSlot = (govProposalAt c p).votingEndSlot := by
  obtain ⟨_, incPath⟩ := (joinedSees path).1
  have fixed := (scheduleFixed inc c d _ cfg reached incPath first.record).2
  have realm : (configAt d cfg).govRealm = (configAt c cfg).govRealm := by rw [fixed]
  obtain ⟨one, same⟩ := kept.oneProposalPerNumber p q first.is second.is
    (first.realm.trans (realm.symm.trans second.realm.symm)) (first.number.trans second.number.symm)
  have fields := same.same
  refine ⟨one.symm, ?_, ?_⟩
  · rw [← first.kind, ← second.kind, fields]
  · rw [fields]

/-- The use-once proof needs preservation at the first instruction, over
    the entire interval, and at the individual intervening entries. -/
theorem proposalUsedOnceOfKeeps (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (c₁ c₁' c₂ c₂' : Chain) (between : List TxEntry) (reached : Reached entry inc c₁)
    (use₁ : Uses inc gov cfg number c₁ c₁') (use₂ : Uses inc gov cfg number c₂ c₂')
    (path : HistoryPath (JoinedStep inc gov) c₁' between c₂)
    (govFirst : GovernanceKeeps gov.progId c₁ c₁') (govWhole : GovernanceKeeps gov.progId c₁ c₂)
    (governedPath : HistoryPath (GovernedStep inc gov.progId) c₁' between c₂) : False := by
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  have one : ∃ e, EntryStep inc c₁ e c₁' := by
    cases step₁ with
    | incentives run _ => exact ⟨_, run⟩
  obtain ⟨_, one⟩ := one
  have whole := HistoryPath.entry step₁ path
  obtain ⟨_, incBetween⟩ := (joinedSees path).1
  rcases use₁.used reached.1 reached.2.1 with
    ⟨p₁, _, u₁, rfl, applies₁⟩ | ⟨p₁, _, u₁, rfl, applies₁⟩ |
    ⟨d₁, rfl, rfl, ok₁, stepped₁, of₁, names₁, is₁, u₁⟩ <;>
  rcases use₂.used reached.1 reached.2.1 with
    ⟨p₂, _, u₂, rfl, applies₂⟩ | ⟨p₂, _, u₂, rfl, applies₂⟩ |
    ⟨d₂, rfl, rfl, ok₂, stepped₂, of₂, names₂, is₂, u₂⟩
  all_goals obtain ⟨prop, kind, ends⟩ := sameAction reached govWhole whole u₁ u₂
  all_goals first
    | exact absurd kind (by decide)
    | (subst prop; exact not_twice reached one incBetween applies₁ applies₂ ends)
    | exact oneTarget_of_keeps inc d₁ d₂ _ reached stepped₁ stepped₂ (names₁ ▸ govFirst)
        (names₁ ▸ governedPath) (of₁.trans of₂.symm) (is₁.trans is₂.symm)

/-- The original Incentives use-once statement specialized to Futarchy.
    The two uses may be different actions. Any number of transactions,
    cancellations, account closures and time changes may separate them. -/
theorem proposalUsedOnce (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (c₁ c₁' c₂ c₂' : Chain) (between : List TxEntry)
    (calls : ProjectsCalls gov) (reached : Reached entry inc c₁)
    (onChain : Reached Timed.dispatch gov c₁)
    (use₁ : Uses inc gov cfg number c₁ c₁') (use₂ : Uses inc gov cfg number c₂ c₂')
    (path : HistoryPath (JoinedStep inc gov) c₁' between c₂) : False := by
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  obtain ⟨_, first⟩ := step₁.governanceSees
  obtain ⟨_, later⟩ := (joinedSees path).2
  exact proposalUsedOnceOfKeeps inc gov cfg number c₁ c₁' c₂ c₂' between reached use₁ use₂ path
    (keepsHistory calls onChain first) (keepsHistory calls onChain (path_append first later))
    (governedHistory calls (reachedLater onChain first) path)

end Percolator.Futarchy.GovernanceBridge
