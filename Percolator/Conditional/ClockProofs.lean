import Percolator.Conditional.Impl.Clock

/-! Meaning of the one-word result returned by the veto clock.
    These statements concern the exact scalar helpers used in the entry.
    The account checks establish which proposal and target are observed. -/
set_option autoImplicit false

namespace Percolator.Conditional.VetoClock

theorem realEpochDistinct (now delay : UInt64)
    (margin : delay > 1) (fits : now.toNat + delay.toNat < 2^64) :
    (now + delay : UInt64) > 1 := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have lower := UInt64.lt_iff_toNat_lt.mp margin
  omega

theorem scheduledLimit (id epoch applied active deadline : UInt64) (scheduled : epoch > 1) :
    let c := code id id epoch applied
    c > 1 ∧ activation c = epoch ∧ limitFor c active deadline = active := by
  have above := UInt64.lt_iff_toNat_lt.mp scheduled
  have first : (0 : UInt64).toNat < (1 : UInt64).toNat := by decide
  have nz : epoch ≠ 0 := by
    intro eq
    have h := congrArg UInt64.toNat eq
    omega
  have ne : epoch ≠ 1 := by
    intro eq
    have h := congrArg UInt64.toNat eq
    omega
  simp [code, activation, limitFor, nz, ne, scheduled]

theorem replacementVoid (id pending epoch applied active deadline : UInt64)
    (newer : pending > id) :
    let c := code id pending epoch applied
    c = 0 ∧ activation c = 0 ∧ limitFor c active deadline = 0 := by
  have above := UInt64.lt_iff_toNat_lt.mp newer
  have ne : pending ≠ id := by
    intro eq
    have h := congrArg UInt64.toNat eq
    omega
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
