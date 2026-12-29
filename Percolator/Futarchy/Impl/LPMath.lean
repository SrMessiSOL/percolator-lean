import LeanSVM.Verify.DslArith

/-! MetaDAO's launch and finalization accounting in token atoms. -/
set_option autoImplicit false

namespace Percolator.Futarchy.LP
open LeanSVM LeanSVM.Verify.Query LeanSVM.Verify.DslArith

structure Leg where
  base : UInt64
  quote : UInt64
  baseFees : UInt64
  quoteFees : UInt64

/-- The two outcomes share a single allocation. Odd atoms and existing fees stay in spot. -/
@[inline] def allocate (s : Leg) (minBase minQuote : UInt64) : Scalar (Leg × Leg) := do
  let x := s.base >>> 1
  let y := s.quote >>> 1
  Scalar.require (x > 0) Err.invalidArgument
  Scalar.require (y > 0) Err.invalidArgument
  Scalar.require (minBase <= x) Err.invalidArgument
  Scalar.require (minQuote <= y) Err.invalidArgument
  return (⟨s.base - x, s.quote - y, s.baseFees, s.quoteFees⟩, ⟨x, y, 0, 0⟩)

/-- Select each word outside the checked additions for strict compiler replay. -/
@[noinline] def winner (outcome : UInt8) (yes no : UInt64) : UInt64 :=
  if outcome == 1 then yes else no

/-- Only the winning branch can credit spot or the DAO. -/
@[inline] def recover (s pass fail : Leg) (outcome : UInt8) : Scalar Leg := do
  Scalar.require (outcome >= 1) Err.invalidArgument
  Scalar.require (outcome <= 2) Err.invalidArgument
  let x ← checkedAdd s.base (winner outcome pass.base fail.base)
  let y ← checkedAdd s.quote (winner outcome pass.quote fail.quote)
  let fx ← checkedAdd s.baseFees (winner outcome pass.baseFees fail.baseFees)
  let fy ← checkedAdd s.quoteFees (winner outcome pass.quoteFees fail.quoteFees)
  return ⟨x, y, fx, fy⟩

end Percolator.Futarchy.LP
