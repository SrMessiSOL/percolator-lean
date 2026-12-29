import LeanSVM.Verify.TransactionStepCpi
import Percolator.FutarchyGenesisModule

/-! Account counts at the actual Genesis entry, including calls that make CPIs.
    Each occurrence in the instruction's account list counts as one slot. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify

/-- Each arity comes from the account declaration of its operation. -/
def genesisAccounts : UInt8 → Option Nat
  | 0 => some Settle.count
  | 1 => some Cancel.count
  | 2 => some Claims.Init.count
  | 3 | 4 | 5 | 22 => some Claims.Move.count
  | 6 => some Genesis.Install.count
  | 7 | 8 => some Spot.Swap.count
  | 9 | 10 => some Spot.Sweep.count
  | 11 => some Genesis.Launch.count
  | 12 => some LP.Close.count
  | 13 | 14 => some LP.Redeem.count
  | 15 => some Live.Swap.count
  | 16 => some Timed.Configure.count
  | 17 => some Timed.Issue.count
  | 18 | 19 => some Timed.Observe.count
  | 20 => some Percolator.GovernanceModule.OpenRealm.count
  | 21 => some Percolator.GovernanceModule.Propose.count
  | 23 => some Genesis.Begin.count
  | 24 => some Genesis.Propose.count
  | 25 => some Genesis.Append.count
  | 26 => some Genesis.Register.count
  | 27 => some Genesis.Funding.Deposit.count
  | 28 | 29 => some Genesis.Cast.count
  | 30 => some Genesis.Seal.count
  | 31 => some Genesis.Claim.count
  | 32 => some Genesis.Expire.count
  | 34 | 35 => some Admission.Bond.count
  | 36 | 38 | 39 => some Genesis.Funding.Request.count
  | 37 => some Genesis.Funding.Withdraw.count
  | 40 => some Genesis.Emissions.Activate.count
  | 42 => some Genesis.Rewards.Open.count
  | 43 => some Genesis.Rewards.Submit.count
  | 44 => some Genesis.Rewards.Claim.count
  | 45 => some Genesis.Execution.Rate.count
  | 46 => some Genesis.Execution.Weight.count
  | 47 => some Genesis.Execution.NewTarget.count
  | 48 => some Genesis.Execution.UndoRate.count
  | 49 => some Genesis.Execution.UndoWeight.count
  | 50 => some Genesis.Execution.UndoAdd.count
  | _ => none

/-- A successful instruction has an opcode and exactly its declared number
    of accounts. The listed handler produced the same state and CPI trace.
    Neither retired opcode can succeed. -/
def GenesisDispatchArity : Prop := ∀ (dep : Deployment) (c c' : Chain)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
  dep.entrypoint = Genesis.dispatch → EntryStep dep c (.ours ms sg ix calls) c' →
    let op := byteArrayRead ix 0
    0 < ix.size ∧ op ≠ 33 ∧ op ≠ 41 ∧ genesisAccounts op = some ms.length ∧
    ∃ handler, (op, handler) ∈ Genesis.rows ∧ RanCalling handler c ms sg ix dep.progId c' calls

end Percolator.Futarchy.Audit
