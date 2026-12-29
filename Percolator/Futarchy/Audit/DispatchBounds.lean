import LeanSVM.Verify.ChecksInside
import Percolator.FutarchyModule

/-! Bounds on the checks of every instruction of the timed futarchy program.
    The statement follows lean-svm's ChecksInside. It covers the guarded reads
    before the update. Address derivation, continuations, CPIs and compiled
    memory accesses require their own evidence. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM.Verify

def TimedChecksInside : Prop := ChecksInside Timed.dispatch

end Percolator.Futarchy.Audit
