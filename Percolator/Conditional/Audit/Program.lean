import LeanSVM.Verify.TransactionStepFacts
import Percolator.Conditional.Program

/-! # The instructions accepted by the conditional Reward program -/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Program
open LeanSVM LeanSVM.Verify

/-- The five Reward instructions, funding and governance, conditional
    auctions, and delivery or release of a veto. Keep the list explicit
    so adding an entry changes the statement reviewed here. -/
def opcodes : List UInt8 :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

/-- For every choice of accounts and signers, a successful call has
    nonempty instruction data and its first byte is on the list. -/
def OnlyListed : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey),
  AgaveTxBounds c ms sg ix → Ran Percolator.Conditional.dispatch c ms sg ix pid c' →
  0 < ix.size ∧ byteArrayRead ix 0 ∈ opcodes

end Percolator.Conditional.Audit.Program
