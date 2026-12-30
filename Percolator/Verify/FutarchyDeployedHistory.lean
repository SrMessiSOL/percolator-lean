import Percolator.Verify.FutarchyDeployed
import Percolator.Verify.FutarchyUsedOnce

/-!
# The deployed Futarchy dispatcher in Incentives histories

Retain the self-call deployment premise through every governance step.
The projection is proved separately by exhaustive dispatch.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify Percolator.Incentives

variable {c d : Chain} {gov inc : Deployment} {es : List TxEntry}

abbrev DeployedStep (gov : Deployment) :=
  EntryStepWhere gov (Deployed gov.progId Timed.dispatch)

/-- The deployment condition must also hold on the prefix from deployment. This prevents
    supplying an arbitrary starting ledger with reused proposal numbers. -/
def DeployedReach (gov : Deployment) (a : Chain) : Prop :=
  gov.entrypoint = Timed.dispatch ∧ gov.progId ≠ systemProgId ∧
  ∃ start past, StartsNew gov.progId start ∧ HistoryPath (DeployedStep gov) start past a

private theorem forgetDeployment (path : HistoryPath (DeployedStep gov) c es d) :
    HistoryPath (EntryStep gov) c es d := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih => exact .entry (EntryStepWhere.step step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

private theorem extendReach (reached : DeployedReach gov c)
    (path : HistoryPath (DeployedStep gov) c es d) : DeployedReach gov d := by
  obtain ⟨program, ne, start, _, fresh, before⟩ := reached
  exact ⟨program, ne, start, _, fresh, path_append before path⟩

/-- The original Incentives preservation contract on a deployed history. -/
theorem keepsDeployedHistory (projects : ProjectsOn gov (DeployedStep gov))
    (reached : DeployedReach gov c) (path : HistoryPath (DeployedStep gov) c es d) :
    GovernanceKeeps gov.progId c d := by
  obtain ⟨program, ne, a, _, fresh, before⟩ := reached
  have start : Reached Timed.dispatch gov a := ⟨program, ne, a, [], fresh, .nil _⟩
  have now : Reached Timed.dispatch gov c := ⟨program, ne, a, _, fresh, forgetDeployment before⟩
  have active : Funded gov.progId a := fun k seen => (fresh.unowned k seen.1).elim
  obtain ⟨live, prior⟩ := projectHistoryOn (gov := gov) (R := DeployedStep gov)
    (fun step => (EntryStepWhere.step step)) projects start active before
  rw [startsBlank gov.progId a fresh] at prior
  exact keeps prior (projectHistoryOn (gov := gov) (R := DeployedStep gov)
    (fun step => (EntryStepWhere.step step)) projects now live path).2

/-- Match JoinedStep while retaining the actual Futarchy call and its
    deployment condition. The original JoinedStep erases these details on the
    Incentives side of a governance instruction. -/
inductive DeployedJoined (inc gov : Deployment) : Chain → TxEntry → Chain → Prop where
  | incentives {a b metas signers data trace} (run : EntryStep inc a (.ours metas signers data trace) b)
      (forGov : Strangers gov a b) : DeployedJoined inc gov a (.ours metas signers data trace) b
  | governance {a b metas signers data trace} (run : DeployedStep gov a (.ours metas signers data trace) b)
      (forInc : Strangers inc a b) : DeployedJoined inc gov a (.other gov.progId) b
  | third {a b p} (forInc : Strangers inc a b) (forGov : Strangers gov a b) : DeployedJoined inc gov a (.other p) b

private theorem otherSteps (other : Strangers gov c d) :
    ∃ seen, HistoryPath (DeployedStep gov) c seen d := by
  induction other with
  | nil => exact ⟨_, .nil _⟩
  | step run _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .entry (e := .other _) run tail⟩

private theorem splitDeployed {op : TxEntry} (step : DeployedJoined inc gov c op d) :
    JoinedStep inc gov c op d ∧ ∃ seen, HistoryPath (DeployedStep gov) c seen d := by
  cases step with
  | incentives run other => exact ⟨.incentives run other, otherSteps other⟩
  | governance run other => exact ⟨.governance (EntryStepWhere.step run) other, _, .entry run (.nil _)⟩
  | third other forGov => exact ⟨.third other forGov, otherSteps forGov⟩

private theorem splitHistory (path : HistoryPath (DeployedJoined inc gov) c es d) :
    HistoryPath (JoinedStep inc gov) c es d ∧ ∃ seen, HistoryPath (DeployedStep gov) c seen d := by
  induction path with
  | nil => exact ⟨.nil _, _, .nil _⟩
  | entry step _ ih =>
    obtain ⟨run, _, start⟩ := splitDeployed step
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.entry run tail, _, path_append start rest⟩
  | reap _ ih =>
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.reap tail, _, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨tail, _, rest⟩ := ih
    exact ⟨.time slot accts tail, _, .time slot accts rest⟩

private theorem governedDeployed (projects : ProjectsOn gov (DeployedStep gov))
    (reached : DeployedReach gov c) (path : HistoryPath (DeployedJoined inc gov) c es d) :
    HistoryPath (GovernedStep inc gov.progId) c es d := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih =>
    obtain ⟨run, _, way⟩ := splitDeployed step
    refine .entry ⟨?_, keepsDeployedHistory projects reached way⟩ (ih (extendReach reached way))
    cases run with
    | incentives run _ => exact .inl run
    | governance _ other => exact .inr other
    | third other _ => exact .inr other
  | reap _ ih => exact .reap (ih (extendReach reached (.reap (.nil _))))
  | time slot accts _ ih => exact .time slot accts (ih (extendReach reached (.time slot accts (.nil _))))

/-- At most one use along deployed executions, including different action
    kinds and intervening transactions that close records. -/
theorem usedOnceOfProjection (inc gov : Deployment) (cfg : Pubkey) (number : UInt64)
    (c₁ c₁' c₂ c₂' : Chain) (between : List TxEntry)
    (projects : ProjectsOn gov (DeployedStep gov)) (reached : Reached entry inc c₁)
    (onChain : DeployedReach gov c₁)
    (use₁ : Uses inc gov cfg number c₁ c₁') (use₂ : Uses inc gov cfg number c₂ c₂')
    (path : HistoryPath (DeployedJoined inc gov) c₁' between c₂) : False := by
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  have prior : ∃ seen, HistoryPath (DeployedStep gov) c₁ seen c₁' := by
    cases step₁ with
    | incentives _ other => exact otherSteps other
  obtain ⟨_, first⟩ := prior
  obtain ⟨joined, _, later⟩ := splitHistory path
  exact proposalUsedOnceOfKeeps inc gov cfg number c₁ c₁' c₂ c₂' between reached use₁ use₂ joined
    (keepsDeployedHistory projects onChain first)
    (keepsDeployedHistory projects onChain (path_append first later))
    (governedDeployed projects (extendReach onChain first) path)

end Percolator.Futarchy.GovernanceBridge
