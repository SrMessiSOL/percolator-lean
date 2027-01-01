import Percolator.Conditional.Proofs.ReachableReward
import Percolator.Conditional.Proofs.ReachableConstructors
import Percolator.Conditional.Proofs.ReachableOrdinary
import Percolator.Conditional.Proofs.ReachableStatus
import Percolator.Conditional.Proofs.ReachableCpi
import Percolator.Conditional.Proofs.BooksTerms
import Percolator.Conditional.Proofs.Custody
import Percolator.Conditional.Proofs.OrderSafety
import Percolator.Conditional.Proofs.Release
import Percolator.Conditional.Proofs.Preparation
import Percolator.Conditional.Proofs.Cleanup

/-! # Every successful row preserves the index

Start with an attempt requiring no accounts. The arity theorem for the
actual opcode supplies all accounts needed for its effect theorem.
Both attempts run with exactly the same inputs and CPI handlers.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.ReachableStep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open Percolator.Conditional.Proofs.ReachableFrame
open Percolator.Conditional.Audit.Reachable (OnChain)

private theorem reward0 : Attempt.Exactly dispatch 0 10 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.handleInitReward)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.handleInitReward at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem reward1 : Attempt.Exactly dispatch 1 6 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.startEpochEntry)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.startEpochEntry at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem reward2 : Attempt.Exactly dispatch 2 7 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.handleSubmitBid)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.handleSubmitBid at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem reward3 : Attempt.Exactly dispatch 3 6 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.settleEpochEntry)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.settleEpochEntry at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem reward4 : Attempt.Exactly dispatch 4 9 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.claimQuoteEntry)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.claimQuoteEntry at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem reward5 : Attempt.Exactly dispatch 5 9 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := Percolator.Reward.Handlers.collectEntry)
    (by simp [rows])) ok
  unfold Percolator.Reward.Handlers.collectEntry at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem openCount : Attempt.Exactly dispatch 6 4 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := openRealm) (by simp [rows])) ok
  have eq : openRealm = exactly 4 (Handler.entryPda Percolator.GovernanceModule.OpenRealm.vaultAuthority
      Percolator.GovernanceModule.OpenRealm.handler Percolator.GovernanceModule.GErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [eq] at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private theorem proposeCount : Attempt.Exactly dispatch 7 3 := by
  intro d ok
  have ran := d.ran_routed (Program.routes (run := propose) (by simp [rows])) ok
  have eq : propose = exactly 3 (Handler.entry Percolator.GovernanceModule.proposeHandler
      getClockSlot Percolator.GovernanceModule.GErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [eq] at ran
  exact (RanCalling.exactly d.fits ran (by decide)).1

private def Covered (op : UInt8) : Prop := ∀ d : Attempt dispatch op 0, d.ok →
  d.pid ≠ systemProgId → d.pid ≠ splTokenProgId → Linked d.pid d.c → Change d.pid d.c d.committed

private theorem cover {op : UInt8} {n : Nat} (arity : Attempt.Exactly dispatch op n)
    (effect : ∀ d : Attempt dispatch op n, d.ok → d.pid ≠ systemProgId →
      d.pid ≠ splTokenProgId → Linked d.pid d.c → Change d.pid d.c d.committed) : Covered op := by
  intro d ok notSystem notToken links
  let call : Attempt dispatch op n := { d with enough := Nat.le_of_eq (arity d ok).symm }
  exact effect call ok notSystem notToken links

private theorem every : ∀ op ∈ Audit.Program.opcodes, Covered op := by
  simp only [Audit.Program.opcodes, List.forall_mem_cons]
  refine ⟨
    cover reward0 ReachableReward.op0,
    cover reward1 ReachableReward.op1,
    cover reward2 ReachableReward.op2,
    cover reward3 ReachableReward.op3,
    cover reward4 ReachableReward.op4,
    cover reward5 ReachableReward.op5,
    cover openCount ReachableConstructors.op6,
    cover proposeCount ReachableConstructors.op7,
    cover BooksTerms.onlyIf.1 ReachableOrdinary.op8,
    cover BooksOpen.decisionOnlyIf.1 ReachableStatus.op9,
    cover CustodyCreate.created.1 ReachableOrdinary.op10,
    cover Custody.deposits.1.1 ReachableReward.op11,
    cover Custody.deposits.2.1 ReachableReward.op12,
    cover Custody.withdrawals.1.1 ReachableReward.op13,
    cover Custody.withdrawals.2.1 ReachableReward.op14,
    cover Books.openBooksOnlyIf.1 ReachableOrdinary.op15,
    cover OrderSafety.placeExactly ReachableOrdinary.op16,
    cover Books.sealBookOnlyIf.1 ReachableOrdinary.op17,
    cover Books.combineBooksOnlyIf.1 ReachableOrdinary.op18,
    cover Finish.exactAccounts ReachableStatus.op19,
    cover OrderSafety.postExactly ReachableOrdinary.op20,
    cover GovernanceStart.promises.1.1 ReachableStatus.op21,
    cover GovernanceVeto.onlyIf.1 ReachableCpi.op22,
    cover Release.promises.1.1 ReachableOrdinary.op23,
    cover BooksOpen.additionOnlyIf.1 ReachableStatus.op24,
    cover Release.promises.1.2.1 ReachableOrdinary.op25,
    cover Preparation.onlyIf.1.1 ReachableOrdinary.op26,
    cover Preparation.onlyIf.2.1.1 ReachableOrdinary.op27,
    cover Preparation.onlyIf.2.2.1 ReachableOrdinary.op28,
    cover Cleanup.promises.1.1 ReachableOrdinary.op29,
    cover Cleanup.promises.1.2.1 ReachableOrdinary.op30,
    ?_⟩
  intro _ absent
  cases absent

theorem delta {dep : Deployment} {c m : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {calls : List CpiCall} (start : OnChain dep c) (links : Linked dep.progId c)
    (step : EntryStep dep c (.ours ms sg ix calls) m) : Change dep.progId c m := by
  obtain ⟨_, long, _, member, _⟩ := step.row (start.1.1.trans Program.dispatch_eq) Program.unique
  have listed : byteArrayRead ix 0 ∈ Audit.Program.opcodes :=
    List.mem_map_of_mem (f := Prod.fst) member
  have one := Attempt.ofStep step long
  rw [start.1.1] at one
  obtain ⟨d, chain, pid, _, _, _, ok, after, _⟩ := one
  have notSystem := start.1.2.1
  have notToken := start.2
  rw [← pid] at notSystem notToken links ⊢
  rw [← chain] at links ⊢
  rw [← after]
  exact every _ listed d ok notSystem notToken links

end Percolator.Conditional.Proofs.ReachableStep
