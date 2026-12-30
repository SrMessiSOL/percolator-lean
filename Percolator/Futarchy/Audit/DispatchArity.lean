import LeanSVM.Verify.TransactionStepCpi
import Percolator.FutarchyModule

/-! Account counts at the timed futarchy entry, including calls that make CPIs.
    Each occurrence in the instruction's account list counts as one slot. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify

/-- Each arity comes from the account declaration of its operation. -/
def timedAccounts : UInt8 → Option Nat
  | 0 => some Settle.count
  | 1 => some Cancel.count
  | 2 => some Claims.Init.count
  | 3 | 4 | 5 | 22 => some Claims.Move.count
  | 6 => some Seed.Bind.count
  | 7 | 8 => some Spot.Swap.count
  | 9 | 10 => some Spot.Sweep.count
  | 11 => some LP.Launch.count
  | 12 => some LP.Close.count
  | 13 | 14 => some LP.Redeem.count
  | 15 => some Live.Swap.count
  | 16 => some Timed.Configure.count
  | 17 => some Timed.Issue.count
  | 18 | 19 => some Timed.Observe.count
  | 20 => some Percolator.GovernanceModule.OpenRealm.count
  | 21 => some Percolator.GovernanceModule.Propose.count
  | 23 => some Percolator.Reward.Handlers.Setup.count
  | 24 => some Percolator.Reward.Handlers.Start.count
  | 25 => some Percolator.Reward.Handlers.Bid.count
  | 26 => some Percolator.Reward.Handlers.Settle.count
  | 27 => some Percolator.Reward.Handlers.Claim.count
  | 28 => some Seed.Activate.count
  | 29 => some Percolator.Reward.Handlers.Start.count
  | _ => none

/-- A successful instruction has an opcode and exactly its declared number
    of accounts. The listed handler produced the same state and CPI trace. -/
def TimedDispatchArity : Prop := ∀ (dep : Deployment) (c c' : Chain)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
  dep.entrypoint = Timed.dispatch → EntryStep dep c (.ours ms sg ix calls) c' →
    let op := byteArrayRead ix 0
    0 < ix.size ∧ timedAccounts op = some ms.length ∧
    ∃ handler, (op, handler) ∈ Timed.rows ∧ RanCalling handler c ms sg ix dep.progId c' calls

/-- The read-bounds gate may assume at most two account slots for a
    supported instruction. This covers successful source steps, not calls
    rejected at the ABI boundary or aliasing assumptions of the IR checker. -/
def TimedMinimumSlots : Prop :=
  timedAccounts 0 = some 2 ∧
  ∀ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (calls : List CpiCall),
    dep.entrypoint = Timed.dispatch → EntryStep dep c (.ours ms sg ix calls) c' →
    2 ≤ ms.length

end Percolator.Futarchy.Audit
