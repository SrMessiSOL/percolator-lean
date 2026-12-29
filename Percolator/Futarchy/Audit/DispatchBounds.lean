import LeanSVM.Verify.ChecksInside
import Percolator.FutarchyGenesisModule

/-! Bounds on the checks of every instruction of the integrated Genesis program.
    The statement follows lean-svm's ChecksInside. It covers the guarded reads
    before the update. Address derivation, continuations, CPIs and compiled
    memory accesses require their own evidence. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM.Verify

def GenesisChecksInside : Prop := ChecksInside Genesis.dispatch

end Percolator.Futarchy.Audit
