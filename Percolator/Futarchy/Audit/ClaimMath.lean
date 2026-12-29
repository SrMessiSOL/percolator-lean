import Percolator.Futarchy.Impl.ClaimMath

/-!
# One vault, two mutually exclusive claims

These promises concern the transfer plan for one asset. The handler supplies
the outcome and balances. Supply changes assume the specified SPL calls succeed.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open Percolator.Futarchy.Claims

/-- Before settlement a deposit mints one claim on each side for every atom locked. -/
def SplitPair : Prop := ∀ (v : Balances) (t : Plan),
  (plan 3 v).eval = .ok t ↔ v.outcome = 0 ∧ 0 < v.amount ∧
    t.locked.toNat = v.locked.toNat + v.amount.toNat ∧
    t.pay = v.amount ∧ t.pass = v.amount ∧ t.fail = v.amount

/-- Before settlement one claim of each kind buys back one atom of collateral. -/
def MergePair : Prop := ∀ (v : Balances) (t : Plan),
  (plan 4 v).eval = .ok t ↔ v.outcome = 0 ∧ 0 < v.amount ∧
    v.amount ≤ v.pass ∧ v.amount ≤ v.fail ∧
    t.locked.toNat + v.amount.toNat = v.locked.toNat ∧
    t.pay = v.amount ∧ t.pass = v.amount ∧ t.fail = v.amount

/-- Redemption requires a final outcome. Burn both balances and pay only the
    winning balance in full, including zero if the user holds only losing claims. -/
def RedeemWinner : Prop := ∀ (v : Balances) (t : Plan),
  (plan 5 v).eval = .ok t ↔ (v.outcome = 1 ∨ v.outcome = 2) ∧ (0 < v.pass ∨ 0 < v.fail) ∧
    t.locked.toNat + t.pay.toNat = v.locked.toNat ∧
    t.pay = (if v.outcome = 1 then v.pass else v.fail) ∧ t.pass = v.pass ∧ t.fail = v.fail

/-- Only these three operations succeed. The backing changes by the exact transfer. -/
def ClaimConservation : Prop := ∀ (op : UInt8) (v : Balances) (t : Plan),
  (plan op v).eval = .ok t →
    (op = 3 ∨ op = 4 ∨ op = 5) ∧
    (if op = 3 then t.locked.toNat = v.locked.toNat + t.pay.toNat
     else t.locked.toNat + t.pay.toNat = v.locked.toNat)

/-- Check each possible winner separately. A live supply backed before the
    operation stays backed, with exactly the same excess collateral. -/
def ClaimBacking : Prop := ∀ (op : UInt8) (v : Balances) (t : Plan) (isPass : Bool) (supply : Nat),
  (plan op v).eval = .ok t →
  (v.outcome = 0 ∨ v.outcome = (if isPass then 1 else 2)) →
  supply ≤ v.locked.toNat →
  let change := (if isPass then t.pass else t.fail).toNat
  (op ≠ 3 → change ≤ supply) →
  let remaining := if op = 3 then supply + change else supply - change
  remaining ≤ t.locked.toNat ∧ t.locked.toNat - remaining = v.locked.toNat - supply

end Percolator.Futarchy.Audit
