import Std

/-!
# Strict pre-activation window

Delays are written as d + 1 epochs. Positions are offsets in the epoch
where the change was scheduled. All arithmetic is over unbounded naturals.
-/
set_option autoImplicit false
namespace ConditionalReward.Window

def fits (e d vote margin : Nat) : Prop :=
  ∀ offset, offset < e → offset + vote + margin < (d + 1) * e

/-- Tight even for a submission at the last slot of an epoch. -/
theorem guard_iff {e d vote margin : Nat} (positive : 0 < e) :
    fits e d vote margin ↔ vote + margin ≤ d * e := by
  unfold fits
  rw [Nat.add_mul, Nat.one_mul]
  constructor
  · intro ok
    have last := ok (e - 1) (by omega)
    omega
  · intro enough offset inside
    omega

/-- The margin must include both launch and delivery latency. -/
theorem timely {e d vote margin offset startLatency deliveryLatency : Nat}
    (ok : fits e d vote margin) (within : offset < e)
    (latency : startLatency + deliveryLatency ≤ margin) :
    offset + startLatency + vote + deliveryLatency < (d + 1) * e := by
  have := ok offset within
  omega

/-- If no approval has been scheduled, the apply deadline closes the
    remaining path to execution. Once scheduled the activation bound,
    which can be later, matters. -/
def applyBy (endSlot e delay : Nat) := endSlot + (delay + 2) * e

theorem lastPossibleActivation {epochStart slot deadline e delay : Nat}
    (epoch : epochStart ≤ slot) (valid : slot < deadline) :
    epochStart + delay * e < deadline + delay * e := by omega

example : fits 32 4 80 32 := (guard_iff (by decide)).mpr (by decide)
example : ¬fits 32 3 80 32 := by rw [guard_iff (by decide)]; decide

#print axioms guard_iff
#print axioms timely
#print axioms lastPossibleActivation
end ConditionalReward.Window
