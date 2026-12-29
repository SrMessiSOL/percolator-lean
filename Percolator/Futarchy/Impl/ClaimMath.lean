import LeanSVM.Verify.DslArith

/-! Conditional claims on one underlying asset. Each split backs a pair of
    mutually exclusive claims. The outcome comes from the decision account. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Claims
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith

structure Balances where
  locked : UInt64
  outcome : UInt8
  amount : UInt64
  pass : UInt64
  fail : UInt64
  decimals : UInt8
  bump : UInt8

/-- New backing, underlying transfer, then the two amounts to mint or burn. -/
structure Plan where
  locked : UInt64
  pay : UInt64
  pass : UInt64
  fail : UInt64

/-- Keep selection outside the checked subtraction's control flow. -/
@[noinline] def winningBalance (outcome : UInt8) (yes no : UInt64) : UInt64 :=
  if outcome == 1 then yes else no

/-- Separate the two disjunctions from the transfer plan for strict replay. -/
@[noinline] def redeemable (outcome : UInt8) (yes no : UInt64) : Bool :=
  (outcome == 1 || outcome == 2) && (yes > 0 || no > 0)

@[inline] def plan (op : UInt8) (v : Balances) : Scalar Plan := do
  if op == 3 then
    Scalar.require (v.outcome == 0 && v.amount > 0) Err.invalidArgument
    let locked ← checkedAdd v.locked v.amount
    return ⟨locked, v.amount, v.amount, v.amount⟩
  else if op == 4 then
    Scalar.require (v.outcome == 0 && v.amount > 0 && v.amount <= v.pass && v.amount <= v.fail)
      Err.invalidArgument
    let locked ← checkedSub v.locked v.amount
    return ⟨locked, v.amount, v.amount, v.amount⟩
  else
    Scalar.require (op == 5) Err.invalidArgument
    Scalar.require (redeemable v.outcome v.pass v.fail) Err.invalidArgument
    let pay := winningBalance v.outcome v.pass v.fail
    let locked ← checkedSub v.locked pay
    return ⟨locked, pay, v.pass, v.fail⟩

end Percolator.Futarchy.Claims
