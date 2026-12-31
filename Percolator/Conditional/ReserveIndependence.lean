import Percolator.Conditional.ReadProofs
import Percolator.Reward.Proofs.CollectRun
import LeanSVM.Verify.Simd0460Bridge

/-!
# Guarded auction reads and the account growth reserve

Use lean-svm's SIMD-0460 bridge on the source handler's actual guarded
query. On serialized transactions, replacing the bytes of one slot's
growth reserve by an arbitrary function preserves the result, including
program errors. The slot can be any non-duplicate slot in the transaction.
The statement ends at the guarded read. PDA gates, writes, CPI, and
compiler-generated memory operations require separate proofs.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Percolator.Conditional.ReserveReads
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Simd0460
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract

section General

variable {k : Nat} {ι α β : Type} {len : UInt64}

def Independent (h : Handler k ι len α β) : Prop :=
  ∀ (x : Query.Inputs ι) (p : Query.Cursor ι) (s : SvmState), len.toNat ≤ x.ix.size →
    GrowthReserveIndependent len.toNat x p h.toUpdateN.read.run s

theorem of_bounded (h : Handler k ι len α β) (bounded : h.toUpdateN.Bounded) :
    Independent h := by
  intro x p s enough
  exact Query.growthReserveIndependent_of_bounded h.toUpdateN.read (bounded x enough)

/-- The two executions retain their own memory but return the same
    success value or error code. No hypothesis about the noise is needed. -/
theorem serialized (h : Handler k ι len α β) (independent : Independent h)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (enough : len.toNat ≤ ix.size)
    (slot : Fin ms.length) (ordinary : b.nonDup slot = true) (noise : Ptr → UInt8) :
    let p := Query.slotCursor b index
    let changed := poisonSlotGrowthReserve b.sPre (b.dataPtr slot) (b.acct slot).data.size noise
    ∃ r : Except UInt64 α,
      h.toUpdateN.read.run p b.sPre = Query.result b.sPre r ∧
      h.toUpdateN.read.run p changed = Query.result changed r := by
  exact independent (Query.inputs c ms sg ix pid index) (Query.slotCursor b index) b.sPre enough _
    (Query.decodeSlots b index full (MemStackOr.refl b.sPre _) enough)
    (decodeSlots_poisonSlotGrowthReserve b index full enough slot ordinary noise)

end General

/- Every local guarded read uses the very same proof as the dispatcher. -/

theorem collectIndependent (t : UInt64) :
    Independent (Percolator.Reward.Handlers.collect t) :=
  of_bounded _ (Percolator.Reward.Proofs.Collect.bounded t)

theorem openRealmIndependent (s : PdaSigner (Fin Percolator.GovernanceModule.OpenRealm.count)) (t : UInt64) :
    Independent (Percolator.GovernanceModule.OpenRealm.handler s t) := of_bounded _ (Reads.openRealmBounded s t)

theorem proposeIndependent (t : UInt64) :
    Independent (Percolator.GovernanceModule.proposeHandler t) := of_bounded _ (Reads.proposeBounded t)

theorem configureIndependent (t : UInt64) :
    Independent (Funding.configureHandler t) := of_bounded _ (Reads.configureBounded t)

theorem openDecisionIndependent (t : UInt64) :
    Independent (Opening.decisionHandler t) := of_bounded _ (Reads.openDecisionBounded t)

theorem openPositionIndependent (t : UInt64) :
    Independent (Custody.openHandler t) := of_bounded _ (Reads.openPositionBounded t)

theorem depositQuoteIndependent (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    Independent (Custody.Move.putQuote s t) := of_bounded _ (Reads.depositQuoteBounded s t)

theorem depositCoinIndependent (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    Independent (Custody.Move.putCoin s t) := of_bounded _ (Reads.depositCoinBounded s t)

theorem withdrawQuoteIndependent (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    Independent (Custody.Move.takeQuote s t) := of_bounded _ (Reads.withdrawQuoteBounded s t)

theorem withdrawCoinIndependent (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64) :
    Independent (Custody.Move.takeCoin s t) := of_bounded _ (Reads.withdrawCoinBounded s t)

theorem openBooksIndependent (t : UInt64) :
    Independent (Batches.openHandler t) := of_bounded _ (Reads.openBooksBounded t)

theorem placeOrderIndependent (t : UInt64) :
    Independent (Orders.placeHandler t) := of_bounded _ (Reads.placeOrderBounded t)

theorem sealBookIndependent (t : UInt64) :
    Independent (Batches.sealHandler t) := of_bounded _ (Reads.sealBookBounded t)

theorem combineBooksIndependent (t : UInt64) :
    Independent (Batches.combineHandler t) := of_bounded _ (Reads.combineBooksBounded t)

theorem finishDecisionIndependent (s : PdaSigner (Fin Close.Finish.count)) (t : UInt64) :
    Independent (Close.handler s t) := of_bounded _ (Reads.finishDecisionBounded s t)

theorem postOrderIndependent (t : UInt64) :
    Independent (Orders.postHandler t) := of_bounded _ (Reads.postOrderBounded t)

theorem openVetoIndependent (t : UInt64) :
    Independent (Challenge.start t) := of_bounded _ (Reads.openVetoBounded t)

theorem finishVetoIndependent (s : PdaSigner (Fin Challenge.Finish.count)) (t : UInt64) :
    Independent (Challenge.finish s t) := of_bounded _ (Reads.finishVetoBounded s t)

theorem releaseVetoIndependent (t : UInt64) :
    Independent (Challenge.unusedHold t) := of_bounded _ (Reads.releaseVetoBounded t)

theorem openAdditionIndependent (t : UInt64) :
    Independent (Opening.additionHandler t) := of_bounded _ (Reads.openAdditionBounded t)

theorem releaseRemainderIndependent (t : UInt64) :
    Independent (Challenge.childHold t) := of_bounded _ (Reads.releaseRemainderBounded t)

#print axioms serialized
#print axioms finishVetoIndependent
end Percolator.Conditional.ReserveReads
