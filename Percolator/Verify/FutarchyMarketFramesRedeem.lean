import Percolator.Verify.FutarchyClaimFrames
import Percolator.Futarchy.Proofs.LP

/-!
# LP redemption and the claims dispatcher

Opcodes 13 and 14 make a single signed call to this program. The explicit
link below requests its target, data, accounts and committed result, and
the matching nested execution of opcode 5.
The generic nested CPI policy alone does not supply that link.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.GovernanceBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.LP

set_option maxHeartbeats 300000
set_option maxRecDepth 2048

variable {c d : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {calls : List CpiCall} {host : VerifyCpiHandler}

/-- A successful outer run made its declared self-call and the runtime
    executed the nested claim with its account order, writable and signer
    flags. This premise contains no condition on governance records. -/
def RedeemLink (host : VerifyCpiHandler) (pid : Pubkey) (c d : Chain) : Prop :=
  ∀ (isQuote : Bool) (outer : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    AgaveTxBounds c outer sg ix →
    RanWith host (if isQuote then LP.redeemQuote else LP.redeemBase) c outer sg ix pid d calls →
    ∃ count : Redeem.count ≤ outer.length,
      let x := trailingInputs c outer sg ix pid (prefixIndex Redeem.count count) Redeem.count
      let accounts := Handler.calledWith x Redeem.claim () c.slot ()
      let metas := accounts.map (fun e => (⟨e.1, e.2.1⟩ : TxAccMeta))
      let signers := (accounts.filter fun e => e.2.2).map Prod.fst
      let data : ByteArray := ⟨#[5]⟩
      AfterCall host pid [5] accounts c d ∧
        AgaveTxBounds c metas signers data ∧ ClaimLinks c metas signers data pid ∧
        ∃ nested, RanCalling Claims.redeem c metas signers data pid d nested

/-- Both LP redemption opcodes inherit the preservation theorem for opcode 5. -/
theorem projectLpRedeem (isQuote : Bool) (bounds : AgaveTxBounds c ms sg ix)
    (live : Funded pid c) (link : RedeemLink host pid c d)
    (ran : RanWith host (if isQuote then LP.redeemQuote else LP.redeemBase) c ms sg ix pid d calls) :
    Funded pid d ∧ project pid c = project pid d := by
  obtain ⟨_, _, valid, links, _, accepted⟩ := link isQuote ms sg ix calls bounds ran
  exact projectClaimRedeem valid live links accepted

end Percolator.Futarchy.GovernanceBridge
