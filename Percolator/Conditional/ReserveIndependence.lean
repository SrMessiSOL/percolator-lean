import Percolator.Conditional.Program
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

/- Each specialization takes the same boundedness obligation as the
   corresponding handler in ChecksInside. Signed handlers are quantified
   over the actual signer supplied by the address gate. -/

theorem opening (t : UInt64) (ok : (Opening.decisionHandler t).toUpdateN.Bounded) :
    Independent (Opening.decisionHandler t) := of_bounded _ ok

theorem addition (t : UInt64) (ok : (Opening.additionHandler t).toUpdateN.Bounded) :
    Independent (Opening.additionHandler t) := of_bounded _ ok

theorem place (t : UInt64) (ok : (Orders.placeHandler t).toUpdateN.Bounded) :
    Independent (Orders.placeHandler t) := of_bounded _ ok

theorem «seal» (t : UInt64) (ok : (Batches.sealHandler t).toUpdateN.Bounded) :
    Independent (Batches.sealHandler t) := of_bounded _ ok

theorem combine (t : UInt64) (ok : (Batches.combineHandler t).toUpdateN.Bounded) :
    Independent (Batches.combineHandler t) := of_bounded _ ok

theorem finish (s : PdaSigner (Fin Close.Finish.count)) (t : UInt64)
    (ok : (Close.handler s t).toUpdateN.Bounded) :
    Independent (Close.handler s t) := of_bounded _ ok

theorem post (t : UInt64) (ok : (Orders.postHandler t).toUpdateN.Bounded) :
    Independent (Orders.postHandler t) := of_bounded _ ok

theorem startVeto (t : UInt64) (ok : (Challenge.start t).toUpdateN.Bounded) :
    Independent (Challenge.start t) := of_bounded _ ok

theorem finishVeto (s : PdaSigner (Fin Challenge.Finish.count)) (t : UInt64)
    (ok : (Challenge.finish s t).toUpdateN.Bounded) :
    Independent (Challenge.finish s t) := of_bounded _ ok

theorem takeQuote (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64)
    (ok : (Custody.Move.takeQuote s t).toUpdateN.Bounded) :
    Independent (Custody.Move.takeQuote s t) := of_bounded _ ok

theorem takeCoin (s : PdaSigner (Fin Custody.Move.count)) (t : UInt64)
    (ok : (Custody.Move.takeCoin s t).toUpdateN.Bounded) :
    Independent (Custody.Move.takeCoin s t) := of_bounded _ ok

end Percolator.Conditional.ReserveReads
