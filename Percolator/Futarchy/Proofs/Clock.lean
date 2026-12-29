import Percolator.Futarchy.Audit.Clock
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslPubkeyQuery
open Percolator.Futarchy.Audit Percolator.Futarchy.Timed
open Percolator.Incentives (GovProposal)
open Percolator.Futarchy.Spot (Pool idle)

private theorem positiveWide (x : Wide) :
    nonzero x = true ↔ x.lo ≠ 0 ∨ x.hi ≠ 0 := by
  by_cases h : x.lo = 0 <;> simp [nonzero, choose, h]

theorem clockConfiguration : ClockConfiguration := by
  intro slot a v
  dsimp only
  intro h
  svm_query_ok [configureHandler, idle, Pool.q.dao, Pool.q.interval] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨_, active, dao, prior, pos, cap, rfl⟩ := h
  rw [positiveWide] at cap
  exact ⟨.tail _ (.head _), of_decide_eq_true dao, active, prior, pos, cap, rfl, rfl⟩

theorem clockMandate : ClockMandate := by
  intro slot a v
  dsimp only
  intro h ok
  svm_query_ok [issueHandler, Pool.q.interval, GovProposal.q.passed, GovProposal.q.pad,
    GovProposal.q.actionKind, GovProposal.q.realm, Pool.q.dao, readKey, pubkeyField,
    GovProposal.q.proposalId, GovProposal.q.votingEndSlot] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, step, passed, pad, kind, realm, rfl⟩ := h
  simp only [issueHandler, Scalar.eval_ok_require, decide_eq_true_eq] at ok
  exact ⟨len, step, passed, pad, kind, of_decide_eq_true realm, ok, rfl⟩

theorem clockCreation : ClockCreation := fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem clockLaunch : ClockLaunch := by
  intro slot a v pair
  dsimp only
  intro h ok
  svm_query_ok [startHandler, startWith, Decision.q.pool, Decision.q.coveredThrough, Pool.q.interval,
    Pool.q.delaySlots, Pool.q.initialLo, Pool.q.initialHi] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨opening, eligible, key, empty, step, rfl⟩ := h
  simp only [startHandler, startWith, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require,
    decide_eq_true_eq, exists_unit] at ok
  obtain ⟨_, computed, delay, interval, rfl⟩ := ok
  have early : slot < opening.deadline := by
    simp only [LP.launchWith, Scalar.eval_ok_bind, Scalar.eval_ok_require,
      decide_eq_true_eq, exists_unit] at computed
    exact computed.1
  rw [UInt64.lt_iff_toNat_lt, MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp early))] at delay
  rw [UInt64.lt_iff_toNat_lt, MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp early))] at interval
  refine ⟨eligible, computed, of_decide_eq_true key, empty, rfl, rfl, step, rfl, ?_, ?_, rfl, rfl⟩
  all_goals dsimp only; omega

theorem clockWindow : ClockWindow := by
  intro slot a w
  dsimp only
  intro h
  svm_query_ok [sealHandler, window, Pool.q.decision, Decision.q.pool, Decision.q.outcome,
    Decision.q.coveredThrough, Decision.q.endSlot, Pool.q.startSlot, Pool.q.lastSlot,
    Pool.q.pObsLo, Pool.q.pObsHi, Pool.q.pSumLo, Pool.q.pSumHi,
    Pool.q.fObsLo, Pool.q.fObsHi, Pool.q.fSumLo, Pool.q.fSumHi] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, active, decision, pool, pending, empty, rfl⟩ := h
  exact ⟨len, active, of_decide_eq_true decision, of_decide_eq_true pool, pending, empty, rfl⟩

theorem clockReserves : ClockReserves := by
  intro slot a v
  dsimp only
  intro h
  svm_query_ok [sampleHandler, Pool.q.interval, Pool.q.capLo, Pool.q.capHi,
    Pool.q.sObsLo, Pool.q.sObsHi, Pool.q.sSumLo, Pool.q.sSumHi, Pool.q.base, Pool.q.quote,
    Pool.q.passBase, Pool.q.passQuote, Pool.q.failBase, Pool.q.failQuote] at h
  obtain ⟨_, clock, rfl⟩ := h
  exact ⟨clock, rfl⟩

private theorem elapsed_nat (a b : UInt64) :
    (if a < b then b - a else 0 : UInt64).toNat = b.toNat - a.toNat := by
  by_cases h : a < b
  · rw [ite_eq_left h, MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))]
  · rw [ite_eq_right h, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr h))]
    rfl

theorem clockWeight : ClockWeight := by
  intro w slot
  simp only [weight, choose, decide_eq_true_eq, elapsed_nat]
  by_cases h : w.last < w.start
  · rw [ite_eq_left h, Nat.max_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))]
  · rw [ite_eq_right h, Nat.max_eq_right (Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr h))]

theorem clockSample : ClockSample := by
  intro slot v n
  dsimp only
  simp only [sampleHandler, advance, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, exists_unit, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
  by_cases due : v.interval ≤ slot - v.clock.last <;>
    simp [sample, choose, selectWide, due, eq_comm]

theorem clockSeal : ClockSeal := by
  intro slot w t
  simp only [sealHandler, finish, Scalar.eval_ok_bind, Scalar.eval_ok_require,
    Scalar.eval_ok_pure, exists_unit, decide_eq_true_eq]
  rw [eq_comm (a := (_, _)) (b := t)]

theorem clockNoDrift : ClockNoDrift := by
  intro w a b ha hb
  simp only [sealHandler, finish, decide_eq_true ha, decide_eq_true hb]

theorem clockTie : ClockTie := by
  intro slot w t gap same ok
  obtain ⟨_, _, _, rfl⟩ := (clockSeal slot w t).mp ok
  rw [same]
  simp [wins]

private theorem coverage (w : Window) :
    Timed.covered w = true ↔ w.start < w.last ∧ nonzero w.pass.total = true ∧
      nonzero w.fail.total = true := by
  by_cases t : w.start < w.last <;> cases p : nonzero w.pass.total <;>
    cases f : nonzero w.fail.total <;> simp [Timed.covered, choose, t, p, f]

theorem clockCoverage : ClockCoverage := by
  intro w
  by_cases f : w.fail.total.lo = 0 <;> by_cases p : w.pass.total.lo = 0 <;>
    simp [coverage, positiveWide, f, p]

theorem clockMissingFails : ClockMissingFails := by
  intro w t
  dsimp only
  intro h
  have no : Timed.covered w = false := by
    cases h1 : Timed.covered w
    · rfl
    exfalso
    rw [coverage, positiveWide, positiveWide] at h1
    obtain ⟨a,b,c⟩ := h1
    rcases h with late | ⟨x,y⟩ | ⟨x,y⟩
    · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp late) (UInt64.lt_iff_toNat_lt.mp a)
    · exact b.elim (fun z => z x) (fun z => z y)
    · exact c.elim (fun z => z x) (fun z => z y)
  simp [no, wins]

theorem clockWrites : ClockWrites := fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem clockBounds : ClockBounds := by
  intro slot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsl_bounded configureHandler slot
  · dsl_safe configureHandler slot
  · dsl_bounded issueHandler slot
  · dsl_safe issueHandler slot
  · dsl_bounded startHandler slot
  · dsl_safe startHandler slot
  · dsl_bounded sampleHandler slot
  · dsl_safe sampleHandler slot
  · dsl_bounded sealHandler slot
  · dsl_safe sealHandler slot

end Percolator.Futarchy.Proofs
