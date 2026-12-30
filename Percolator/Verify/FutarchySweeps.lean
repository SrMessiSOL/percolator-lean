import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TransactionTransfer
import LeanSVM.Verify.DslLedgerExt
import Percolator.Futarchy.Impl.SpotTrade

/-!
# Fee collection preserves accounts outside the classic SPL transfer

The sweep has already written the pool when it calls SPL. The call either
leaves a committed account as it was at that point, or moves tokens
between two 165-byte accounts. Both are too large for a governance record.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedCpiHandler
open Percolator.Futarchy.Spot

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Only the source and destination can differ from the state after
    the pool writes. Their exact sizes hold on both sides of the instruction.
    No assumption about writable keys is required from the submitter. -/
theorem sweepFrame (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : Fin Sweep.count → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true)
    (inj : ∀ i j, idx i = idx j → i = j)
    {before done : SvmState} {v : Sweep.Claim} {new : Unit}
    (memory : MemStackOr b.sPre before (dirtyData b (slotsListN 1 fun _ => idx Sweep.pool)))
    (low : before.stackSp = STACK_MEM_HI - 184)
    (policy : CpiPolicyNested pid before.cpiHandler)
    (caller : before.callerProgramId = pubkeyToBytes pid)
    (privileges : before.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : before.callerSlots = b.sPre.callerSlots)
    (run : Sweep.payTreasury.run v new (Query.slotCursor b idx) before = .ok () done)
    (agree : ∀ j, d.accts j = (commitIx c ms sg done).accts j) :
    ∀ j, d.accts j = (commitIx c ms sg before).accts j ∨
      (144 < (c.acctOrEmpty j).data.size ∧ 144 < (d.acctOrEmpty j).data.size) := by
  have outside (i : Fin Sweep.count) (free : Sweep.pool ≠ i) :
      idx i ∉ slotsListN 1 (fun _ => idx Sweep.pool) := fun member => by
    obtain ⟨_, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
    exact free (inj _ _ same)
  have distinct : Sweep.vault ≠ Sweep.treasury := by decide
  have enough : Sweep.payTreasury.auth.minStack ≤ before.stackSp.toNat := by
    rw [low]
    decide
  have high : before.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [low]
    decide
  obtain ⟨allowed, result⟩ := Sweep.payTreasury.transferred b idx full policy memory enough
    high caller privileges lens (outside Sweep.vault (by decide)) (outside Sweep.treasury (by decide))
    (fun same => distinct (inj _ _ same)) run (final := done) (fun _ _ => rfl)
  have token : b.key (idx Sweep.tokenProgram) = splTokenProgId := by
    change (b.key (idx Sweep.tokenProgram) == splTokenProgId) = true at allowed
    exact eq_of_beq allowed
  obtain ⟨_, moved, other⟩ := result token
  intro j
  by_cases src : j = b.key (idx Sweep.payTreasury.src)
  · subst j
    right
    have was := moved.source.2.1
    have now := moved.sourceBytes.2.1.trans was
    have same : d.acctOrEmpty (b.key (idx Sweep.payTreasury.src)) =
        (commitIx c ms sg done).acctOrEmpty (b.key (idx Sweep.payTreasury.src)) := by
      unfold Chain.acctOrEmpty
      rw [agree]
    rw [same, was, now]
    decide
  by_cases dst : j = b.key (idx Sweep.payTreasury.dst)
  · subst j
    right
    have was := moved.destination.2.1
    have now := moved.destinationBytes.2.1.trans was
    have same : d.acctOrEmpty (b.key (idx Sweep.payTreasury.dst)) =
        (commitIx c ms sg done).acctOrEmpty (b.key (idx Sweep.payTreasury.dst)) := by
      unfold Chain.acctOrEmpty
      rw [agree]
    rw [same, was, now]
    decide
  exact .inl ((agree j).trans (other j src dst))

end Percolator.Futarchy.GovernanceBridge
