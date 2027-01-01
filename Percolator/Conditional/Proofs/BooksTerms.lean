import LeanSVM.Verify.HandlerMeetsCreate
import Percolator.Conditional.Audit.BooksTerms
import Percolator.Conditional.Proofs.Books
import Percolator.Incentives.Proofs.Records

/-! # The one-time configuration creates exactly the signed terms. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksTerms
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open Percolator.Conditional.Funding Percolator.Conditional.Audit.BooksTerms
open Percolator.GovernanceModule (realmSpec)
open Percolator.Incentives (IncentiveConfig)
open Percolator.Reward.Rec (Reward)

private theorem row : ((8 : UInt8), exactly Configure.count
    (Handler.createEntry createTerms configureHandler Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : configure = exactly Configure.count
      (Handler.createEntry createTerms configureHandler Err.invalidArgument) Err.invalidArgument :=
    congrArg (fun run => exactly Configure.count run Err.invalidArgument) (funext fun _ => DslEvent.verifiedBody_eq ..)
  rw [← eq]
  simp [rows]

private theorem safe (slot : UInt64) : (configureHandler slot).toUpdateN.Safe := by
  exact (configureHandler slot).toVerifiedHandlerN.safe (tSpecs := nofun)
    nofun nofun nofun nofun (fun _ _ _ _ _ _ _ _ _ => nofun)

theorem accounts (d : Call) :
    (∀ p ∈ (configureHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [configureHandler, realmSpec, Reward.account, Reward.accountOf]
  exact Iff.rfl

theorem reads (d : Call) (v : View) :
    (configureHandler d.c.slot).read.eval d.inputs = .ok v ↔ d.Links ∧ d.params = v := by
  unfold Call.Links
  rw [← d.ix_size_iff 73 (by decide)]
  query_ok [configureHandler, DslPubkeyQuery.readKey, Query.arg, IncentiveConfig.eval_q.epochLenSlots,
    IncentiveConfig.eval_q.activationDelayEpochs, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨size, prog, realm, mint, target, quote, rfl⟩
    exact ⟨⟨size, prog, realm, mint, target, quote⟩, rfl⟩
  · rintro ⟨⟨size, prog, realm, mint, target, quote⟩, rfl⟩
    exact ⟨size, prog, realm, mint, target, quote, rfl⟩

theorem valid (v : View) (slot n : UInt64) :
    ((configureHandler slot).compute v slot).eval = .ok n ↔ Valid v n := by
  simp only [configureHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure,
    exists_unit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Books.product_ok, Books.sum_ok]
  exact Iff.rfl

private theorem seeds (d : Call) : createTerms.address.flatBytes d.inputs = d.seeds :=
  List.append_nil _

private theorem made (d : Call) (ok : d.ok) :
    d.Allowed ∧ ∃ n, Valid d.params n ∧ d.AccountMade (configureHandler d.c.slot) createTerms d.params n := by
  obtain ⟨⟨count, distinct, specs, v, n, read, plan⟩, did⟩ := d.met_create_routed configureHandler
    (Program.routes row) (safe _) (Reads.configureBounded _) nofun ok
  obtain ⟨linked, rfl⟩ := (reads d v).mp read
  have founded := did _ _ read plan
  have canonical := (d.address_iff createTerms.owned).mp founded.address
  rw [seeds] at canonical
  have good := (valid d.params d.c.slot n).mp plan
  exact ⟨⟨count, distinct, founded.system, (accounts d).mp specs, linked,
    ⟨n, good⟩, canonical, founded.created.unused⟩, n, good, founded⟩

theorem payerEmpty (d : Call) (ok : d.ok) :
    0 < missing d.c.rent d.terms Terms.size → d.payer.old.data.size = 0 := by
  obtain ⟨_, _, _, it⟩ := made d ok
  exact fun h => it.created.payerEmpty (Nat.lt_of_sub_pos h)

theorem onlyIf : OnlyIf :=
  ⟨Attempt.exactlyOf (inner := Handler.createEntry createTerms configureHandler Err.invalidArgument)
    (tooMany := Err.invalidArgument) (fun d ok => d.ran_routed (Program.routes row) ok),
    fun d ok => (made d ok).1⟩

theorem works : Works := by
  intro d allowed pays rent plain plainPayer
  obtain ⟨n, good⟩ := allowed.valid
  refine d.meets_create_routed configureHandler (Program.routes row) (safe _) (Reads.configureBounded _)
    (fun _ none => nomatch none) (Nat.le_of_eq allowed.linked.1.symm)
    ⟨allowed.count, allowed.distinct, (accounts d).mpr allowed.auth, d.params, n,
      (reads d _).mpr ⟨allowed.linked, rfl⟩, (valid d.params d.c.slot n).mpr good⟩ ?_ nofun
  refine d.can_create ?_ ⟨trivial, trivial, trivial, trivial⟩ allowed.system ?_
    allowed.unused allowed.auth.1 pays plain plainPayer rent
  · rw [seeds]
    exact allowed.canonical
  · exact d.apart_of_distinct allowed.count allowed.distinct (by decide)

theorem effect : Effect := by
  intro d ok
  obtain ⟨_, n, good, created⟩ := made d ok
  obtain ⟨fresh, paid, _, bytes⟩ := d.created ok created.created id Terms.readBytes
  have wrote : WroteBut d.c d.committed d.pid [] [d.payer.key, d.terms.key] := created.wrote
  refine ⟨fresh, paid, created.calls, d.onlyChanges wrote (fun _ no => nomatch no) (fun _ mem => mem),
    ?_, n, good, ?_⟩
  · exact (congrArg (fun data => byteArrayReadU32 data 0) bytes).trans
      (Terms.init_marker _ (chosen d.params n) (by decide))
  · exact (congrArg Terms.readBytes bytes).trans (Terms.readBytes_init _ (chosen d.params n) (by decide))

theorem promises : Promises := ⟨onlyIf, works, effect⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksTerms."

end Percolator.Conditional.Proofs.BooksTerms
