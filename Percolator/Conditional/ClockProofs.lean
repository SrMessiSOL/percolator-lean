import Percolator.Conditional.Clock

/-! Meaning of the one-word result returned by the veto clock.
    These statements concern the exact scalar helpers used in the entry.
    The account checks establish which proposal and target are observed. -/
set_option autoImplicit false

namespace Percolator.Conditional.VetoClock

theorem realEpochDistinct (now delay : UInt64)
    (margin : delay > 1) (fits : now.toNat + delay.toNat < 2^64) :
    (now + delay : UInt64) > 1 := by
  omega

theorem scheduledLimit (id epoch applied active deadline : UInt64) (scheduled : epoch > 1) :
    let c := code id id epoch applied
    c > 1 ∧ activation c = epoch ∧ limitFor c active deadline = active := by
  have nz : epoch ≠ 0 := by omega
  have ne : epoch ≠ 1 := by omega
  simp [code, activation, limitFor, nz, ne, scheduled]

theorem replacementVoid (id pending epoch applied active deadline : UInt64)
    (newer : pending > id) :
    let c := code id pending epoch applied
    c = 0 ∧ activation c = 0 ∧ limitFor c active deadline = 0 := by
  have ne : pending ≠ id := by omega
  simp [code, activation, limitFor, ne, newer]

theorem consumedVoid (id active deadline : UInt64) :
    let c := code id id 0 1
    c = 0 ∧ limitFor c active deadline = 0 := by
  simp [code, limitFor]

theorem unscheduledLimit (id active deadline : UInt64) :
    let c := code id id 0 0
    c = 1 ∧ activation c = 0 ∧ limitFor c active deadline = deadline := by
  simp [code, activation, limitFor]

#print axioms realEpochDistinct
#print axioms scheduledLimit
#print axioms replacementVoid
#print axioms consumedVoid
#print axioms unscheduledLimit

end Percolator.Conditional.VetoClock
