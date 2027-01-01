import LeanSVM.Verify.HandlerClosesForm
import Percolator.Conditional.Impl.Layout

/-!
# Funding a book or a ticket

The payer signs the creation of one record, chooses who can activate it,
and may cancel it before activation. Both sizes start with the same header.
The program replaces that header on activation, preserving the payer for
the final rent refund. The operator and payer can be the same key.
-/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery

svm_struct Prepared marker "BPRE" where
  | payer    : pubkey @ 8
  | operator : pubkey @ 40

namespace Preparation

accounts Prepare := cell, payer, system
accounts Cancel := cell, payer

open Prepare in
/-- The PDA seeds are "BPRB", payer and little-endian nonce. -/
@[inline] def createBook : CreateCall (Fin count) Prepared Unit where
  address := { tag := 0x42525042, seed1 := .account payer, seed2 := .u64Ix 1, account := cell }
  payer := payer
  system := system
  size := Book.size
  contents := fun v _ _ _ => Prepared.init v

open Prepare in
/-- The PDA seeds are "BPRT", payer and little-endian nonce. -/
@[inline] def createTicket : CreateCall (Fin count) Prepared Unit where
  address := { tag := 0x54525042, seed1 := .account payer, seed2 := .u64Ix 1, account := cell }
  payer := payer
  system := system
  size := Ticket.size
  contents := fun v _ _ _ => Prepared.init v

open Prepare in
@[inline] def prepare (op : UInt64) (_ : UInt64) : Handler 0 (Fin count) 41 Prepared Unit where
  targets := nofun
  specs := [(cell, { writable := true }), (payer, { writable := true, signer := true })]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 41) Err.invalidInstructionData
    return ⟨← readKey payer, ← argPubkey 9⟩
  compute := fun _ _ => Scalar.pure ()
  fields := nofun
  event := fun _ slot _ => ⟨op, slot, 0, 0, 0⟩

@[inline] def bookHandler := prepare 26
@[inline] def ticketHandler := prepare 27

@[inline] def cancelSpec : AccountSpec (Fin Cancel.count) where
  writable := true
  owner := .program
  minSize := Prepared.size
  tag := some (0, Prepared.marker)
  errTag := Err.invalidAccountData

open Cancel in
@[inline] def cancelBase (_ : UInt64) : Handler 1 (Fin count) 1 Unit Unit where
  targets := fun _ => cell
  specs := [(cell, cancelSpec), (payer, { signer := true, writable := true })]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Prepared.q.payer cell) (.account payer)) Err.invalidAccountData
    let bytes ← size cell
    check (bytes == Book.size || bytes == Ticket.size) Err.invalidAccountData
  compute := fun _ _ => Scalar.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨28, slot, 0, 0, 0⟩

@[inline] def cancelHandler (now : UInt64) := (cancelBase now).closes 0 Cancel.payer

end Preparation
end Percolator.Conditional
