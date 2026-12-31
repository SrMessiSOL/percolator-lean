import Percolator.Conditional.Proofs.ReachableKey
import Percolator.Conditional.Proofs.ReachableVeto
import Percolator.Conditional.Proofs.BooksOpen
import Percolator.Conditional.Proofs.GovernanceStart
import Percolator.Conditional.Proofs.GovernanceFinish

/-! # Locking a proposal and publishing a decision

The writes here change only the first word of an existing GVRP. The reads
supply both kind bytes of that word. The veto also updates a previously
approved original. The two publication lemmas describe the writes before
any external calls.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableStatus
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open Percolator.Conditional.Audit.Numbering
open Percolator.Conditional.Proofs.ReachableFrame Percolator.Conditional.Proofs.ReachableKey
open Percolator.Incentives (GovProposal PROPOSAL PASSED VETOED)
open Percolator.GovernanceModule (VETO GovRealm)
open Percolator.Reward.Rec (Reward)

variable {c m : Chain} {gov k : Pubkey}

def Checked (gov : Pubkey) (c m : Chain) (k : Pubkey) (ws : Contract.Words) : Prop :=
  m.acctOrEmpty k = { c.acctOrEmpty k with data :=
    DslLifecycle.applyWordsBytes (c.acctOrEmpty k).data ws } → Frame gov c m k

private theorem checkedWrites {xs : List (Pubkey × Contract.Words)} (links : Linked gov c)
    (notSystem : gov ≠ systemProgId) (w : WroteBut c m gov xs [])
    (each : ∀ p ∈ xs, Checked gov c m p.1 p.2) : ∀ k, Frame gov c m k := by
  intro key
  by_cases member : key ∈ xs.map Prod.fst
  · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp member
    apply each p listed
    cases h : c.accts p.1 with
    | none =>
      have own := w.owned p listed
      simp only [Chain.acctOrEmpty, h] at own
      exact absurd own.symm notSystem
    | some a =>
      have now := w.written p listed List.not_mem_nil a h
      simp only [Chain.acctOrEmpty, h, now]
      rw [TypedRecord.afterWrites_eq]
  · exact ReachableKey.same links (w.others key member List.not_mem_nil)

theorem allWrites {xs : List (Pubkey × Contract.Words)} (links : Linked gov c)
    (notSystem : gov ≠ systemProgId) (w : WroteBut c m gov xs [])
    (each : ∀ p ∈ xs, Checked gov c m p.1 p.2) : Change gov c m :=
  frame links (checkedWrites links notSystem w each)

private theorem beforeCalls {xs : List (Pubkey × Contract.Words)} (links : Linked gov c)
    (notSystem : gov ≠ systemProgId) (w : WroteBut c m gov xs [])
    (each : ∀ p ∈ xs, Checked gov c m p.1 p.2) :
    Change gov c m ∧ ∀ k, Shape gov m k → Shape gov c k :=
  ⟨allWrites links notSystem w each, fun k => (checkedWrites links notSystem w each k).back⟩

private theorem interior {xs : List (Pubkey × Contract.Words)} (w : Wrote c m gov xs) :
    WroteBut c m gov xs [] :=
  WroteBut.of_agree w (fun _ _ => rfl) w.slot

theorem smallWrite {ws : Contract.Words} {n : Nat}
    (sz : (c.acctOrEmpty k).data.size = n)
    (np : n ≠ GovProposal.size.toNat) (nr : n ≠ GovRealm.size.toNat)
    (nm : n ≠ Percolator.Rec.Market.size.toNat) (ni : n ≠ Incentives.IncentiveConfig.size.toNat) :
    Checked gov c m k ws := by
  intro eq
  have after : (m.acctOrEmpty k).data.size = n := by
    rw [eq]
    exact (DslLifecycle.applyWordsBytes_size _ _).trans sz
  exact sized sz after np nr np nm ni

private theorem putStatus (old : record gov c k) (passed kind target pad : UInt8)
    (action : kind = (valueAt c k).actionKind) (recipient : target = (valueAt c k).targetKind)
    (legal : Status (valueAt c k) passed) :
    Checked gov c m k (GovProposal.set [.word0 PROPOSAL passed kind target pad]).words := by
  intro eq
  have sz := old.2.2.1
  have after : (m.acctOrEmpty k).data.size = GovProposal.size.toNat := by
    rw [eq]
    exact (DslLifecycle.applyWordsBytes_size _ _).trans sz
  have decoded : valueAt m k = { valueAt c k with magic := PROPOSAL, passed := passed,
      actionKind := kind, targetKind := target, pad := pad } := by
    unfold valueAt
    rw [eq]
    exact GovProposal.readBytes_set _ [.word0 PROPOSAL passed kind target pad] (Nat.le_of_eq sz.symm)
  have tag : (valueAt c k).magic = PROPOSAL := old.2.2.2
  refine ⟨?_, fun _ => old.2, ?_, ?_⟩
  · intro _
    refine ⟨⟨by rw [eq]; exact old.1, by rw [eq]; exact old.2.1, after, ?_⟩, ?_, ?_⟩
    · change (valueAt m k).magic = PROPOSAL
      rw [decoded]
    · rw [decoded, action, recipient, ← tag]
    · rw [decoded]
      exact legal
  · intro h
    exact False.elim ((by decide : GovProposal.size.toNat ≠ GovRealm.size.toNat)
      (sz.symm.trans h.2.2.1))
  · exact extSize after (by decide) (by decide)

private theorem openFields {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (code : UInt64) (decision terms config proposal : Fin n)
    (watch : UInt8 → Query (Fin n) 1 Pubkey) (v : Opening.View)
    (read : (Opening.handler code decision terms config proposal watch d.c.slot).read.eval d.inputs = .ok v) :
    (valueAt d.c (d.key proposal)).passed = 0 ∧
    v.kind = (valueAt d.c (d.key proposal)).actionKind ∧
    v.targetKind = (valueAt d.c (d.key proposal)).targetKind := by
  query_ok [Opening.handler, Terms.q.reward, Terms.q.realm, GovProposal.q.realm, GovProposal.eval_q.passed,
    GovProposal.eval_q.pad, GovProposal.eval_q.actionKind, DslPubkeyQuery.readKey, GovProposal.eval_q.targetKind,
    GovProposal.eval_q.proposalId, GovProposal.eval_q.votingEndSlot, Terms.eval_q.period, Terms.eval_q.epoch,
    Terms.eval_q.delay, Terms.eval_q.batches, Terms.eval_q.lot, Terms.eval_q.proposalPot, Terms.eval_q.vetoPot,
    Reward.eval_q.rate, Reward.eval_q.rollover] at read
  obtain ⟨_, _, _, _, zero, _, _, _, rfl⟩ := read
  exact ⟨zero, rfl, rfl⟩

theorem publishFields {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (decision terms config proposal escrow mint token : Fin n) (v : Close.View)
    (read : (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v) :
    (valueAt d.c (d.key proposal)).passed = 0 ∧
    v.kind = (valueAt d.c (d.key proposal)).actionKind ∧
    v.targetKind = (valueAt d.c (d.key proposal)).targetKind ∧ d.key token = splTokenProgId := by
  query_ok [Close.readMarket, Session.q.terms, Session.q.proposal, Session.q.reward, Terms.q.realm,
    GovProposal.q.realm, Session.eval_q.outcome, Session.eval_q.number, GovProposal.eval_q.proposalId,
    Session.eval_q.endSlot, GovProposal.eval_q.votingEndSlot, GovProposal.eval_q.passed, GovProposal.eval_q.pad,
    DslPubkeyQuery.requireKeyEqConst_eval_ok_iff, GovProposal.eval_q.actionKind, GovProposal.eval_q.targetKind,
    Session.eval_q.deadline, Terms.eval_q.batches, Session.eval_q.created, Session.eval_q.combined,
    Session.eval_q.gap, Session.eval_q.budget, Session.eval_q.vetoHeld, Session.eval_q.passSpent,
    Session.eval_q.failSpent, Session.eval_q.passBurn, Session.eval_q.failBurn, and_assoc] at read
  obtain ⟨_, _, _, _, _, _, _, _, zero, _, _, _, spl, _, _, rfl⟩ := read
  exact ⟨zero, rfl, rfl, spl⟩

private theorem publish {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (decision terms config proposal escrow mint token : Fin n) (v : Close.View) (r : Close.Result)
    (read : (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v)
    (old : record d.pid d.c (d.key proposal)) :
    Checked d.pid d.c m (d.key proposal) (Close.publish v r).words := by
  obtain ⟨zero, kind, tgt, _⟩ := publishFields d decision terms config proposal escrow mint token v read
  refine putStatus old (if r.outcome == 1 then PASSED else 0) v.kind v.targetKind
    (if r.outcome == 1 then 0 else 1) kind tgt ?_
  split
  · exact .approve zero
  · rw [← zero]
    exact .same

open Percolator.Conditional.Challenge.Start in
private theorem grants {d : Audit.GovernanceStart.Call} {v : Challenge.Grant}
    (seen : Audit.GovernanceStart.Observed d v) :
    let q := valueAt d.c (d.key Challenge.Start.proposal)
    q.passed = 0 ∧ VETO = q.actionKind ∧ v.targetKind = q.targetKind := by
  obtain ⟨_, _, _, read⟩ := seen
  query_ok [Challenge.start, Session.eval_q.used, GovProposal.eval_q.pad, GovProposal.eval_q.passed,
    DslPubkeyQuery.readKey, DslPubkeyQuery.pubkeyField, GovProposal.eval_q.targetKind,
    GovProposal.eval_q.proposalId, GovProposal.eval_q.votingEndSlot, Terms.eval_q.period,
    Session.eval_q.vetoHeld, Session.eval_q.vetoVirtual, and_assoc] at read
  obtain ⟨_, link, _, _, _, _, zero, rfl⟩ := read
  exact ⟨zero, (ReachableVeto.checkLink d terms original target proposal link).symm, rfl⟩

private theorem locked {op : UInt8} {n : Nat} (d : Attempt dispatch op n)
    (decision config proposal : Fin n) (v : Opening.View) (r : Opening.Plan)
    (notSystem : d.pid ≠ systemProgId) (links : Linked d.pid d.c)
    (session : (d.c.acctOrEmpty (d.key decision)).data.size = Session.size.toNat)
    (reward : (d.c.acctOrEmpty (d.key config)).data.size = Reward.size.toNat)
    (old : record d.pid d.c (d.key proposal))
    (fields : (valueAt d.c (d.key proposal)).passed = 0 ∧
       v.kind = (valueAt d.c (d.key proposal)).actionKind ∧
       v.targetKind = (valueAt d.c (d.key proposal)).targetKind)
    (opened : Audit.BooksOpen.Opened d decision config proposal v r) : Change d.pid d.c d.committed := by
  apply allWrites links notSystem opened.2
  intro p listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact smallWrite session (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite reward (by decide) (by decide) (by decide) (by decide)
  · refine putStatus old 0 v.kind v.targetKind 2 fields.2.1 fields.2.2 ?_
    rw [← fields.1]
    exact .same

open Percolator.Conditional.Opening.Decision in
theorem op9 (d : Attempt dispatch 9 count) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, v, r, ⟨_, _, specs, read⟩, _, opened⟩ := BooksOpen.decisionEffect d ok
  have ses := ((d.sat_record decision (unused Session.size) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have old := ((d.sat_record proposal (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.head _)))))).2.2
  simp only [Opening.decisionHandler, Opening.decisionBase] at read
  exact locked d decision config proposal v r notSystem links ses.2.2.1 cfg.2.2.1 old
    (openFields d 9 decision terms config proposal _ v read) opened

open Percolator.Conditional.Opening.Addition in
theorem op24 (d : Attempt dispatch 24 count) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, v, r, ⟨_, _, specs, read⟩, _, opened⟩ := BooksOpen.additionEffect d ok
  have ses := ((d.sat_record decision (unused Session.size) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have old := ((d.sat_record proposal (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.head _)))))).2.2
  simp only [Opening.additionHandler, Opening.additionBase] at read
  exact locked d decision config proposal v r notSystem links ses.2.2.1 cfg.2.2.1 old
    (openFields d 24 decision terms config proposal _ v read) opened

open Percolator.Conditional.Challenge.Start in
theorem op21 (d : Attempt dispatch 21 count) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (_notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  obtain ⟨_, v, seen, _, wrote⟩ := GovernanceStart.effect d ok
  obtain ⟨zero, kind, recipient⟩ := grants seen
  obtain ⟨_, _, specs, _⟩ := seen
  have ses := ((d.sat_record decision (unused Session.size) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have first := ((d.sat_record original (Session.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have old := ((d.sat_record proposal (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).2.2
  apply allWrites links notSystem wrote
  intro p listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact smallWrite ses.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite first.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · refine putStatus old 0 VETO v.targetKind 2 kind recipient ?_
    rw [← zero]
    exact .same

open Percolator.Conditional.Close.Finish in
theorem before19 (d : Audit.Finish.Call) (ok : d.ok) (v : Close.View) (r : Close.Result)
    (read : (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v)
    (notSystem : d.pid ≠ systemProgId) (links : Linked d.pid d.c) (m : Chain)
    (w : Wrote d.c m d.pid (Audit.Finish.changes d v r)) :
    Change d.pid d.c m ∧ ∀ k, Shape d.pid m k → Shape d.pid d.c k := by
  obtain ⟨_, _, _, _, specs, _⟩ := GovernanceFinish.onlyIf d ok
  have ses := ((d.sat_record decision (Session.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have old := ((d.sat_record proposal (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.head _)))))).2.2
  apply beforeCalls links notSystem (interior w)
  intro p listed
  simp only [Audit.Finish.changes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact smallWrite ses.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite cfg.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact publish d decision terms config proposal escrow mint token v r read old

open Percolator.Conditional.Challenge.Finish in
theorem before22 (d : Audit.GovernanceVeto.Call) (s : Challenge.State) (r : Close.Result)
    (obs : Audit.GovernanceVeto.Observed d s r) (notSystem : d.pid ≠ systemProgId) (links : Linked d.pid d.c)
    (m : Chain) (w : Wrote d.c m d.pid (Audit.GovernanceVeto.changes d s r)) :
    Change d.pid d.c m ∧ ∀ k, Shape d.pid m k → Shape d.pid d.c k := by
  obtain ⟨read, approved, originalKind, kind, recipient⟩ := ReachableVeto.identifies obs
  obtain ⟨_, _, _, specs, _⟩ := obs
  have ses := ((d.sat_record decision (Session.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.head _))).2.2
  have cfg := ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have old := ((d.sat_record proposal (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.head _)))))).2.2
  have prior := ((d.sat_record target (proposalSpec true) rfl rfl rfl rfl (by decide)).mp
    (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).2.2
  apply beforeCalls links notSystem (interior w)
  intro p listed
  simp only [Audit.GovernanceVeto.changes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact smallWrite ses.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact smallWrite cfg.2.2.1 (by decide) (by decide) (by decide) (by decide)
  · exact publish d decision terms config proposal escrow mint token s.market r read old
  · refine putStatus prior (if r.outcome == 1 then VETOED else PASSED) s.action s.targetKind 0 kind recipient ?_
    split
    · exact .revoke approved originalKind
    · change Status (valueAt d.c (d.key target)) 1
      rw [← approved]
      exact .same

open Percolator.Conditional.Close.Finish Percolator.Conditional.Audit.GovernanceFinish in
theorem op19 (d : Audit.Finish.Call) (ok : d.ok) (notSystem : d.pid ≠ systemProgId)
    (notToken : d.pid ≠ splTokenProgId) (links : Linked d.pid d.c) : Change d.pid d.c d.committed := by
  let sig := gate.signer d.inputs
  obtain ⟨_, ran⟩ := d.ran_with_routed (Program.routes (GovernanceFinish.signedRow sig)) ok
  obtain ⟨_, v, r, read, _, kept⟩ :=
    Handler.ran_signed_ours (fun _ => checks sig) (authority := gate) (call := burnCall)
      (when_ := nonzero) (dupErr := Err.invalidArgument) (owned := rfl) (unsigned := fun _ _ _ => rfl)
      (fun _ => GovernanceFinish.safe sig _) (fun _ => GovernanceFinish.bounded sig _)
      GovernanceFinish.sized d.fits ran.ranCalling
  have seen := ((GovernanceFinish.read_iff d sig v).mp read).1
  have spl := (publishFields d decision terms config proposal escrow mint token v seen).2.2.2
  have other : d.key token ≠ d.pid := fun e => notToken (e.symm.trans spl)
  obtain ⟨⟨mid, wrote, ours, zero⟩, _⟩ := kept other
  obtain ⟨base, old⟩ := before19 d ok v r seen notSystem links mid wrote
  exact ReachableKey.lift links base old ours zero

end Percolator.Conditional.Proofs.ReachableStatus
