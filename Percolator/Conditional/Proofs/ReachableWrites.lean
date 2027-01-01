import Percolator.Conditional.Proofs.ReachableKey

/-! A local check on each written key suffices to preserve all the other records. -/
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
  m.acctOrEmpty k = { c.acctOrEmpty k with
    data := DslLifecycle.applyWordsBytes (c.acctOrEmpty k).data ws } → Frame gov c m k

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

theorem beforeCalls {xs : List (Pubkey × Contract.Words)} (links : Linked gov c)
    (notSystem : gov ≠ systemProgId) (w : WroteBut c m gov xs [])
    (each : ∀ p ∈ xs, Checked gov c m p.1 p.2) :
    Change gov c m ∧ ∀ k, Shape gov m k → Shape gov c k :=
  ⟨allWrites links notSystem w each, fun k => (checkedWrites links notSystem w each k).back⟩

theorem interior {xs : List (Pubkey × Contract.Words)} (w : Wrote c m gov xs) :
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

end Percolator.Conditional.Proofs.ReachableStatus
