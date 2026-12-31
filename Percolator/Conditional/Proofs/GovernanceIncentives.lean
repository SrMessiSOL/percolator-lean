import Percolator.Conditional.Audit.GovernanceIncentives
import Percolator.Conditional.Proofs.ReachableBurn
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect
import Percolator.Incentives.Proofs.VetoAddEffect

/-! # From a linked cancellation to the Incentives postconditions -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.GovernanceIncentives
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceDelivery
open Percolator.Conditional.Audit.GovernanceIncentives
open Percolator.Incentives

private theorem packet {ix : ByteArray} {op : UInt8} (data : ix.data.toList = [op]) :
    0 < ix.size ∧ byteArrayRead ix 0 = op := by
  obtain rfl : ix = ⟨[op].toArray⟩ := by
    apply ByteArray.ext
    rw [← data, Array.toArray_toList]
  exact ⟨Nat.succ_pos _, rfl⟩

private theorem relay {d : Call} {s : Challenge.State} {r : Close.Result}
    (direct : Issued d s r) (deployed : Registered d) {op : UInt8} (choice : opcode s = op)
    (n : Nat) (enough : n ≤ (metasOf (sent d op)).length) :
    ∃ e : Attempt Percolator.Incentives.entry op n, OnChain d e ∧
      (∀ i : Fin n, e.key i =
        ((metasOf (sent d op))[i.val]'(Nat.lt_of_lt_of_le i.isLt enough)).key) ∧
      ∀ (k : Pubkey), (k, true, false) ∈ sent d op →
        (e.committed.acctOrEmpty k).data.size = (e.c.acctOrEmpty k).data.size →
        (e.c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
          (d.committed.acctOrEmpty k).data = (e.committed.acctOrEmpty k).data := by
  obtain ⟨source, words, time, accepted⟩ : ∃ (source : Chain) (words : List (Pubkey × HandlerContract.Contract.Words)),
      source.sysvars = d.c.sysvars ∧ AcceptedAll d.cpi (d.key distributor) [opcode s]
        (sent d (opcode s)) d.pid words source d.committed := by
    rcases direct with plain | combined
    · exact ⟨d.c, changes d s r, rfl, GovernanceDelivery.acceptance d s r plain deployed.1⟩
    · obtain ⟨_, paid, clock, _, delivered⟩ :=
        GovernanceBurn.acceptance d s r combined (ReachableBurn.observedFrame combined.2.1) deployed.1
      exact ⟨paid, [], clock, delivered⟩
  rw [choice] at accepted
  obtain ⟨written, c, after, _, same, clock, ran, holds⟩ :=
    AcceptedAll.ran (entry := Percolator.Incentives.entry) deployed accepted
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, _, bounds, run, endOK, rfl⟩ := ran
  let e : Attempt Percolator.Incentives.entry op n :=
    ⟨c, d.key distributor, signers, ix, metasOf (sent d op), inner, linked, returns, enough,
      bounds, packet data, policy, unlinked⟩
  have executed : Percolator.Incentives.entry ACC_MEM_LO e.start = .ok () post := run
  have committed : e.committed = commitIx c e.metas signers post := by
    unfold Attempt.committed
    rw [e.result_of_run executed endOK]
  refine ⟨e, ⟨rfl, clock.trans time, data, rfl, post, executed, endOK⟩, fun _ => rfl, ?_⟩
  intro k member size small
  rw [committed] at size ⊢
  have sizes : (c.acctOrEmpty k).data.size = (written.acctOrEmpty k).data.size := by
    have len := congrArg (fun a => a.data.length) (same (k, true, false) member)
    simpa [CpiAccountSnapshot.of] using len
  have agreed := holds k false member (size.trans sizes) (by rw [← sizes]; exact small)
  have bytes := congrArg (·.data) agreed
  simp only [CpiAccountSnapshot.of] at bytes
  exact ByteArray.ext (Array.toList_inj.mp bytes)

private theorem copied {d : Call} {op : UInt8} {n : Nat}
    {e : Attempt Percolator.Incentives.entry op n} (ok : e.ok)
    (i : Fin n) {R : Type} (read : ByteArray → R)
    (unchanged : (e.account i read).OnlyDataChanges) {k : Pubkey} (key : e.key i = k)
    (small : (e.account i read).old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (write : (e.committed.acctOrEmpty k).data.size = (e.c.acctOrEmpty k).data.size →
      (e.c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        (d.committed.acctOrEmpty k).data = (e.committed.acctOrEmpty k).data) :
    read (d.committed.acctOrEmpty k).data = (e.account i read).after := by
  subst k
  have kept : e.committed.acctOrEmpty (e.key i) = e.after.acctOrEmpty (e.key i) :=
    (e.after_survivor ok (by
      have data : e.after.acctOrEmpty (e.key i) =
          { e.c.acctOrEmpty (e.key i) with data := (e.after.acctOrEmpty (e.key i)).data } :=
        unchanged.2.1
      rw [data]
      exact unchanged.1)).symm
  rw [write (by rw [kept]; exact unchanged.2.2) small, kept]
  rfl

private theorem rate {d : Call} {s : Challenge.State} {r : Close.Result}
    (direct : Issued d s r) (deployed : Registered d) (choice : opcode s = 8) :
    RateCancelled d := by
  obtain ⟨e, chain, keys, write⟩ := relay direct deployed choice VetoRateAcc.count (by
    change 2 ≤ 2
    decide)
  change VetoRate at e
  have ok : e.ok := chain.2.2.2.2
  have allowed := vetoRate_onlyIf e ok
  have action := vetoRate_effect e ok
  have cfgSize : e.cfg.old.data.size = IncentiveConfig.size.toNat := allowed.2.2.2.1.2.1.2.2.1
  have cfg : configAfter d = e.cfg.after := by
    refine copied (d := d) ok VetoRateAcc.cfg IncentiveConfig.readBytes action.2.1 ?_ ?_ ?_
    · exact keys VetoRateAcc.cfg
    · rw [cfgSize]
      decide
    · exact write _ (List.Mem.head _)
  exact ⟨e, chain, allowed, cfg.trans action.1⟩

private theorem weight {d : Call} {s : Challenge.State} {r : Close.Result}
    (direct : Issued d s r) (deployed : Registered d) (choice : opcode s = 10) :
    WeightCancelled d := by
  obtain ⟨e, chain, keys, write⟩ := relay direct deployed choice VetoWeightAcc.count (by
    change 3 ≤ 3
    decide)
  change VetoWeight at e
  have ok : e.ok := chain.2.2.2.2
  have allowed := vetoWeight_onlyIf e ok
  have action := vetoWeight_effect e ok
  have cfgSize : e.cfg.old.data.size = IncentiveConfig.size.toNat := allowed.2.2.2.1.2.1.2.2.1
  have cfg : configAfter d = e.cfg.after := by
    refine copied (d := d) ok VetoWeightAcc.cfg IncentiveConfig.readBytes action.2.2.2.1 ?_ ?_ ?_
    · exact keys VetoWeightAcc.cfg
    · rw [cfgSize]
      decide
    · exact write _ (List.Mem.head _)
  have size : e.target.old.data.size = IncentiveTarget.size.toNat := allowed.2.2.2.2.1.2.1.2.2.1
  have watchAfter : IncentiveTarget.readBytes (d.committed.acctOrEmpty (d.key watch)).data = e.target.after := by
    refine copied (d := d) ok VetoWeightAcc.target IncentiveTarget.readBytes action.2.2.2.2.1 ?_ ?_ ?_
    · exact keys VetoWeightAcc.target
    · rw [size]
      decide
    · exact write _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  exact ⟨e, chain, allowed, watchAfter.trans action.1, by rw [cfg]; exact action.2.1⟩

private theorem add {d : Call} {s : Challenge.State} {r : Close.Result}
    (direct : Issued d s r) (deployed : Registered d) (choice : opcode s = 11) :
    AdditionCancelled d := by
  obtain ⟨e, chain, keys, write⟩ := relay direct deployed choice VetoAddAcc.count (by
    change 4 ≤ 4
    decide)
  change VetoAdd at e
  have ok : e.ok := chain.2.2.2.2
  have allowed := vetoAdd_onlyIf e ok
  have action := vetoAdd_effect e ok
  have cfgSize : e.cfg.old.data.size = IncentiveConfig.size.toNat := allowed.2.2.2.1.2.1.2.2.1
  have cfg : configAfter d = e.cfg.after := by
    refine copied (d := d) ok VetoAddAcc.cfg IncentiveConfig.readBytes action.2.2.2.2.2.2.1 ?_ ?_ ?_
    · exact keys VetoAddAcc.cfg
    · rw [cfgSize]
      decide
    · exact write _ (List.Mem.head _)
  exact ⟨e, chain, allowed, action.1, action.2.1, by rw [cfg]; exact action.2.2.2.1,
    by rw [cfg]; exact action.2.2.2.2.1⟩

theorem effect : Audit.GovernanceIncentives.Effect := by
  intro d s r direct deployed
  have chosen : opcode s = 8 ∨ opcode s = 10 ∨ opcode s = 11 := by
    unfold opcode
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rcases chosen with yes | yes | yes
  · exact Or.inl ⟨yes, rate direct deployed yes⟩
  · exact Or.inr (Or.inl ⟨yes, weight direct deployed yes⟩)
  · exact Or.inr (Or.inr ⟨yes, add direct deployed yes⟩)

#print axioms effect

end Percolator.Conditional.Proofs.GovernanceIncentives
