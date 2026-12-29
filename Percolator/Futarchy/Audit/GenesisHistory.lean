import Percolator.Futarchy.Audit.GenesisVote
import Percolator.Futarchy.Audit.GenesisPayout
import Percolator.Futarchy.Audit.GenesisMarkets
import Percolator.Futarchy.Audit.Admission

/-! Compose the handler computations. These statements describe the arithmetic
    of a single election or decision given its linked inputs. Token custody,
    instruction ordering and the execution of other programs are separate. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Genesis

/-- Two disjoint sets of supporters cannot both meet the winning condition
    for the same frozen turnout, even at different confirmation slots. -/
def GenesisExclusiveWinner : Prop := ∀ (a b : Outcome) (s t : UInt64),
  a.voted = b.voted →
  a.support.toNat + b.support.toNat ≤ a.voted.toNat →
  ((sealHandler s).compute a s).eval = .ok () →
  ((sealHandler t).compute b t).eval ≠ .ok ()

/-- The sum of the elected rows equals all payments plus the amount
    presented to the expiry handler, including when either part is zero. -/
def GenesisIssueAccounting : Prop := ∀ (v : Outcome) (rows : List UInt64)
    (s t : UInt64) (paid : Nat) (w : PayoutWindow) (sig : PdaSigner (Fin Expire.count)),
  GenesisRows v.supply v.allocated rows →
  ((sealHandler s).compute v s).eval = .ok () →
  GenesisClaims v.supply w.remaining paid →
  w.deadline = deadlineAt s v.duration →
  ((expireHandler sig t).compute w t).eval = .ok () →
    deadlineAt s v.duration ≤ t ∧
    (rows.map UInt64.toNat).sum = paid + w.remaining.toNat

/-- Follow the aggregate of one decision from initialization, threading
    each successful handler result into the next computation. Cumulative
    deposits and refunds can exceed UInt64 even when the balance fits. -/
inductive AdmissionHistory : UInt64 → Nat → Nat → Prop
  | empty : AdmissionHistory 0 0 0
  | lock {sig : PdaSigner (Fin Admission.Bond.count)} {slot total : UInt64}
      {v : Admission.Deposit} {deposits refunds : Nat} :
      AdmissionHistory v.state.total deposits refunds →
      ((Admission.lockHandler sig slot).compute v slot).eval = .ok total →
      AdmissionHistory total (deposits + v.amount.toNat) refunds
  | refund {sig : PdaSigner (Fin Admission.Bond.count)} {slot total : UInt64}
      {v : Admission.Refund} {deposits refunds : Nat} :
      AdmissionHistory v.state.total deposits refunds →
      ((Admission.releaseHandler sig slot).compute v slot).eval = .ok total →
      AdmissionHistory total deposits (refunds + v.amount.toNat)

def AdmissionBalance : Prop := ∀ (locked : UInt64) (deposits refunds : Nat),
  AdmissionHistory locked deposits refunds → refunds + locked.toNat = deposits

/-- A launch needs exactly the minimum net stake after refunds,
    rounded upward once for the combined balance. -/
def GenesisNetAdmission : Prop := ∀ (v : Gate) (slot : UInt64) (pair : LP.Leg × LP.Leg)
    (deposits refunds : Nat), AdmissionHistory v.locked deposits refunds →
  (((gatedHandler slot).compute v slot).eval = .ok pair ↔
    0 < v.supply.toNat ∧ v.threshold.toNat ≤ 10000 ∧
    refunds + (v.supply.toNat * v.threshold.toNat + 9999) / 10000 ≤ deposits ∧
    ((timed slot).compute v.prior slot).eval = .ok pair)

end Percolator.Futarchy.Audit
