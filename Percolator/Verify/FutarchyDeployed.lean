import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.TransactionStepWhere
import Percolator.Futarchy.Proofs.DispatchArity

/-!
# Instructions called by Futarchy

A self-call must execute the deployed dispatcher. As in Reward's
ClaimArrives, use the runtime link in lean-svm. CpiPolicyNested alone
deliberately leaves a program's direct calls to itself unconstrained.
-/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Dispatch while retaining the concrete CPI handler and linked program list. -/
theorem linkedRow {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {calls : List CpiCall} {c d : Chain}
    {linked : List (List UInt8)} {host : VerifyCpiHandler}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanLinked linked host Timed.dispatch c ms sg ix pid d calls) :
    0 < ix.size ∧ ∃ handler, (byteArrayRead ix 0, handler) ∈ Timed.rows ∧
      RanLinked linked host handler c ms sg ix pid d calls := by
  have eq : Timed.dispatch = dispatchRows Timed.rows Err.invalidInstructionData :=
    funext fun _ => DslEvent.verifiedBody_eq ..
  rw [eq] at ran
  obtain ⟨st, post, ls, h, same, stack, now, time, none, caller, priv, lens, rent, policy,
    unlinked, ok, after, recorded⟩ := ran
  obtain ⟨long, handler, member, done⟩ := dispatchRows_row bounds same ok (by decide)
  exact ⟨long, handler, member, st, post, ls, h, same, stack, now, time, none, caller, priv, lens,
    rent, policy, unlinked, done, after, recorded⟩

/-- Recover the real row and instruction from the nested entry, with the
    metas and signers of that call. -/
theorem calleeRow {pid : Pubkey} {op : UInt8} {rest : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c d : Chain}
    (ran : CalleeRan pid Timed.dispatch (op :: rest) accounts c d) :
    ∃ handler sg ix calls, (op, handler) ∈ Timed.rows ∧ AgaveTxBounds c (metasOf accounts) sg ix ∧
      RanCalling handler c (metasOf accounts) sg ix pid d calls := by
  obtain ⟨host, linked, returns, sg, ix, post, policy, unlinked, data, _, bounds, ok, _, after⟩ := ran
  have full : RanLinked linked host Timed.dispatch c (metasOf accounts) sg ix pid d post.cpiCalls :=
    ⟨{ serializeTxWithCpi c (metasOf accounts) sg ix pid host with
         linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, ok, after, rfl⟩
  obtain ⟨long, handler, mem, done⟩ := linkedRow bounds full
  have first : byteArrayRead ix 0 = op := by
    rw [byteArrayRead, dite_eq_left long]
    change ix.data[0]'long = op
    rw [← Array.getElem_toList]
    simp [data]
  rw [first] at mem
  exact ⟨handler, sg, ix, post.cpiCalls, mem, bounds, done.ranWith.ranCalling⟩

/-- The same exact account-count check applies under a signed call. -/
theorem calleeArity {pid : Pubkey} {op : UInt8} {rest : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c d : Chain}
    (ran : CalleeRan pid Timed.dispatch (op :: rest) accounts c d) :
    Audit.timedAccounts op = some (metasOf accounts).length := by
  obtain ⟨handler, _, _, _, member, bounds, done⟩ := calleeRow ran
  obtain ⟨n, inner, eq, declared, small⟩ := Proofs.guardedRow (op, handler) member
  change handler = exactly n inner Err.invalidArgument at eq
  change Audit.timedAccounts op = some n at declared
  have count := (RanCalling.exactly bounds (eq ▸ done) small).1
  exact count.symm ▸ declared

end Percolator.Futarchy.GovernanceBridge
