import Percolator.Conditional.Audit.GovernanceMargin
import Percolator.Conditional.Proofs.BooksTerms
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Reward.Proofs.ScalarFacts

/-! # Relating the configured delay to all three Incentives actions -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.GovernanceMargin
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator.Conditional.Audit.GovernanceMargin
open Percolator.Incentives
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

private theorem slots (base elapsed len period genesis slot advance : Nat)
    (splitEpoch : base + elapsed = slot - genesis) (last : elapsed < len)
    (margin : period + len + len ≤ advance) :
    slot + period + len < genesis + (base + advance) := by omega

private theorem lowerBound (len delay period genesis slot : Nat) (positive : 0 < len)
    (margin : period + len ≤ (delay - 1) * len) :
    1 < (slot - genesis) / len + delay ∧
    slot + period + len < genesis + ((slot - genesis) / len + delay) * len := by
  have delayed : 1 < delay := by
    apply Classical.byContradiction
    intro low
    have small : delay - 1 = 0 := by omega
    rw [small, Nat.zero_mul] at margin
    omega
  have last := Nat.mod_lt (slot - genesis) positive
  have splitEpoch := Nat.div_add_mod (slot - genesis) len
  rw [Nat.mul_comm len] at splitEpoch
  rw [Nat.sub_mul, Nat.one_mul] at margin
  have enough : len ≤ delay * len := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right len (Nat.le_of_lt delayed)
  have span := Nat.add_le_add_right margin len
  rw [Nat.sub_add_cancel enough] at span
  rw [Nat.add_mul]
  exact ⟨Nat.lt_of_lt_of_le delayed (Nat.le_add_left _ _),
    slots _ _ _ _ _ _ _ splitEpoch last span⟩

private theorem minimum (init : Audit.BooksTerms.Call) (ok : init.ok) :
    0 < init.terms.after.epoch.toNat ∧
    init.terms.after.period.toNat + init.terms.after.epoch.toNat ≤
      (init.terms.after.delay.toNat - 1) * init.terms.after.epoch.toNat := by
  obtain ⟨_, _, _, _, _, n, good, created⟩ := BooksTerms.effect init ok
  obtain ⟨_, _, ⟨epoch, delay⟩, _, _, _, _, margin, total, available, bound, fits, _⟩ := good
  have one : (1 : UInt64) ≤ init.params.delay :=
    UInt64.le_iff_toNat_le.mpr (UInt64.lt_iff_toNat_lt.mp delay)
  have room := UInt64.le_iff_toNat_le.mp fits
  rw [total, bound, UInt64.toNat_sub_of_le _ _ one] at room
  rw [created]
  exact ⟨UInt64.lt_iff_toNat_lt.mp epoch, room⟩

private theorem space {init : Audit.BooksTerms.Call} (ok : init.ok) {c : IncentiveConfig}
    {slot pending : UInt64} (matched : Matched init.terms.after c)
    (activation : pending.toNat = startAfter c (epochAt c slot)) :
    Room init.terms.after c slot pending := by
  obtain ⟨positive, margin⟩ := minimum init ok
  unfold Room
  rw [activation]
  unfold startAfter epochAt
  rw [matched.1, matched.2]
  have earlier := lowerBound init.terms.after.epoch.toNat init.terms.after.delay.toNat
    init.terms.after.period.toNat c.genesisSlot.toNat slot.toNat positive margin
  refine ⟨Nat.lt_trans earlier.1 (Nat.lt_succ_self _), Nat.lt_of_lt_of_le earlier.2 ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

theorem margin : Margin := by
  intro init ok
  refine ⟨?_, ?_, ?_⟩
  · intro d done matched
    exact space ok matched (applyRate_rate d done).2.2.1
  · intro d done matched
    exact space ok matched (applyWeight_weight d done).2.2.1
  · intro d done matched
    obtain ⟨_, _, _, _, _, _, _, _, _, pending, _⟩ := addTarget_effect d done
    exact space ok matched pending

theorem application : Application := by
  intro v slot r c p computed stop delay len
  simp only [Opening.plan, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    exists_unit, beq_iff_eq] at computed
  obtain ⟨last, _, endAt, span, more, duration, elapsed, deadline, due, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    computed
  have durationEq : duration.toNat = span.toNat * v.epoch.toNat := by
    simpa only [show (1 : UInt64).toNat = 1 from rfl, Nat.div_one] using mulDiv_ok elapsed
  change deadline.toNat = _
  rw [(add_ok due).1, durationEq, (add_ok more).1, endAt, stop, len, delay]
  rfl

theorem replaced : Replaced := by
  intro id pending epoch applied active deadline newer
  have different : pending ≠ id := by
    intro same
    rw [same] at newer
    exact UInt64.lt_irrefl _ newer
  have old : VetoClock.code id pending epoch applied = 0 := by
    simp [VetoClock.code, different, newer]
  rw [old]
  exact ⟨rfl, rfl⟩

theorem promises : Promises := ⟨margin, application, replaced⟩

#print axioms promises

end Percolator.Conditional.Proofs.GovernanceMargin
