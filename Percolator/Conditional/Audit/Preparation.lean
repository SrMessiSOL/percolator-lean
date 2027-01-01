import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.PromiseSyntax
import Percolator.Conditional.Program
import Percolator.Conditional.Impl.Preparation

/-!
# Rent for a future book or ticket (26, 27, 28)

The signing payer funds the missing rent at a canonical address. The
nonce and payer choose the address separately for each type. The final
32 bytes appoint the operator who can activate the record. Until that
happens only the original payer may cancel it, and all its lamports
return to that same address. A live book or ticket has a different tag.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Preparation
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Preparation

svm_call Make (op : UInt8) accounts Preparation.Prepare entry Percolator.Conditional.dispatch opcode op
  records cell : Prepared
svm_call Drop accounts Preparation.Cancel entry Percolator.Conditional.dispatch opcode 28
  records cell : Prepared

abbrev Builder := UInt64 → Handler 0 (Fin Prepare.count) 41 Prepared Unit
abbrev Allocation := CreateCall (Fin Prepare.count) Prepared Unit

def Required (op : UInt8) (h : Builder) (allocation : Allocation) : Prop :=
  Attempt.Exactly dispatch op Prepare.count ∧ ∀ d : Make op, d.ok →
    d.ix.size = 41 ∧ d.Meets (h d.c.slot) ∧ allocation.address.matchesPda d.inputs = true

def Sufficient (op : UInt8) (h : Builder) (allocation : Allocation) : Prop :=
  ∀ d : Make op, d.ix.size = 41 → d.Meets (h d.c.slot) →
    allocation.CanCreate d.inputs d.sg d.c.rent → d.ok

def Made (op : UInt8) (tag : UInt32) (bytes : UInt64) : Prop :=
  ∀ d : Make op, d.ok →
    d.payer.signed ∧ d.system.key = systemProgId ∧
    AtCanonical (u32ToLeBytes tag ++ pubkeyToBytes d.payer.key ++
      u64ToLeBytes (byteArrayReadU64 d.ix 1)) d.pid d.cell.key ∧
    New d.c.rent d.pid bytes d.cell ∧ d.cell.Survives ∧
    Paid d.payer (missing d.c.rent d.cell bytes) ∧
    d.cell.after = ⟨d.payer.key, byteArrayReadPubkey d.ix 9⟩ ∧
    byteArrayReadU32 d.cell.new.data 0 = Prepared.marker ∧
    (∀ call ∈ d.calls, call.programIs systemProgId) ∧ d.OnlyChanges [d.payer.key, d.cell.key]

def Cancellable (d : Drop) : Prop :=
  d.Meets (cancelBase d.c.slot) ∧ d.payer.old.lamports.toNat + d.cell.old.lamports.toNat < 2^64

def OnlyIf : Prop :=
  Required 26 bookHandler createBook ∧ Required 27 ticketHandler createTicket ∧
  Drop.ExactlyThisManyAccounts ∧ ∀ d : Drop, d.ok → Cancellable d

def Works : Prop :=
  Sufficient 26 bookHandler createBook ∧ Sufficient 27 ticketHandler createTicket ∧
  ∀ d : Drop, Cancellable d → d.ok

def Effect : Prop :=
  Made 26 0x42525042 Book.size ∧ Made 27 0x54525042 Ticket.size ∧
  ∀ d : Drop, d.ok →
    d.payer.signed ∧ d.payer.key = d.cell.before.payer ∧
    byteArrayReadU32 d.cell.old.data 0 = Prepared.marker ∧
    (d.cell.old.data.size = Book.size.toNat ∨ d.cell.old.data.size = Ticket.size.toNat) ∧
    d.cell.Closed ∧ d.payer.new.lamports.toNat = d.payer.old.lamports.toNat + d.cell.old.lamports.toNat ∧
    d.payer.new = { d.payer.old with lamports := d.payer.new.lamports } ∧ d.OnlyChanges [d.cell.key, d.payer.key]

def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.Preparation
