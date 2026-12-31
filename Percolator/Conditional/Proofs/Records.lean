import LeanSVM.Verify.TypedRecord
import Percolator.Conditional.Impl.Layout

/-! Field reads and write-back laws shared by the conditional instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Percolator.Conditional
open LeanSVM LeanSVM.Verify

svm_record_theorems Book
svm_record_theorems Position
svm_record_theorems Ticket
svm_record_theorems Session
svm_record_theorems Terms
svm_record_theorems Percolator.Reward.Rec.Reward

end Percolator.Conditional
