import Percolator.Verify.CpiBounds

/-!
# Regression examples for helper contracts with a CPI

The entry checks 165 bytes, calls a helper and tries to read bytes 64..71.
The arguments describe one account and two nonzero pointers into the
caller's stack, as in the pinned compiler's resizing CPI fixture.
The tagged and ordinary calls can each go through an intermediate helper
that contains no direct syscall.
-/
set_option autoImplicit false

namespace Percolator.Verify.CpiBounds.Examples
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds

set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def arguments : Array VReg := #[10, 11, 12, 13, 14]

def invoke (two : Bool) (label : String) : Stmt :=
  if two then .callTagWord 4 9 label arguments else .call (some 4) label arguments

def finish (two : Bool) : Term :=
  if two then .retTagWord 4 9 else .ret 4

def resize (two : Bool) : Func where
  name := "resize"
  labelPrefix := "resize"
  isEntry := false
  params := arguments
  blocks := #[⟨0, #[], #[.constImm 9 0,
    .syscall (some 4) "sol_invoke_signed_c" arguments], finish two⟩]

def forward (two : Bool) : Func where
  name := "forward"
  labelPrefix := "forward"
  isEntry := false
  params := arguments
  blocks := #[⟨0, #[], #[invoke two "resize"], finish two⟩]

/-- A stale path keeps an alias of the length across the call. Its
    comparison is identical to the valid path, but cannot establish the
    post-call lower bound. -/
def resizeProgram (two nested reload : Bool) (offset : Int16 := 160) : Program where
  entry := {
    name := "guarded"
    params := #[0]
    blocks := #[
      ⟨0, #[], #[.load .b8 1 0 88, .mov 2 1], .brCmpImm .ult 1 165 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 3 1], .ret 3⟩,
      ⟨2, #[], #[.stackAddr 10 (-128), .stackAddr 11 (-256),
        .constImm 12 1, .constImm 13 0, .constImm 14 0,
        invoke two (if nested then "forward" else "resize"),
        if reload then .load .b8 5 0 88 else .mov 5 2],
        .brCmpImm .uge 5 72 3 #[] 1 #[]⟩,
      ⟨3, #[], #[.load .b8 7 0 offset], .ret 7⟩]
  }
  helpers := if nested then #[forward two, resize two] else #[resize two]
  rodata := ByteArray.empty

private def contract (rank : Nat) : FuncDataLenCert where
  paramKinds := #[.unknown, .unknown, .unknown, .unknown, .unknown]
  rank := rank
  blocks := [(0, {})]

/-- A small manually checkable witness, independent of synthesis. -/
def resizeCertificate (nested : Bool) : DataLenBoundsCert where
  minSlots := 1
  entry := {
    paramKinds := #[.inputPtr]
    rank := 2
    blocks := [
      (0, { regs := [(0, .inputPtr)] }),
      (1, { preCpi := false }),
      (2, { regs := [(0, .inputPtr), (2, .slotDataLen 0)], minLen := [(0, 165)] }),
      (3, { regs := [(0, .inputPtr)], minLen := [(0, 72)], preCpi := false })]
  }
  helpers := if nested then [("resize", contract 0), ("forward", contract 1)]
             else [("resize", contract 0)]

theorem rechecked (two nested : Bool) :
    check (resizeCertificate nested) (resizeProgram two nested true) = true := by
  cases two <;> cases nested <;> decide

theorem staleAlias (two nested : Bool) :
    check (resizeCertificate nested) (resizeProgram two nested false) = false := by
  cases two <;> cases nested <;> decide

theorem nonDecreasingRank (two nested : Bool) :
    let cert := resizeCertificate nested
    check { cert with entry := { cert.entry with rank := 0 } } (resizeProgram two nested true) = false := by
  cases two <;> cases nested <;> decide

/-- Inference is exercised independently. With a valid witness, replay
    rejects using the old register, crossing the bound by one byte, or
    deleting the contract of the nested callee. -/
def exercise (two nested : Bool) : Bool :=
  let good := resizeProgram two nested true
  let stale := resizeProgram two nested false
  let beyond := resizeProgram two nested true 161
  match inferCert good 1 with
  | none => false
  | some cert =>
    check cert good && !checkDataLenBounds cert good &&
    !check cert stale && !check cert beyond &&
    !check { cert with helpers := cert.helpers.filter (·.1 != "resize") } good &&
    (inferCert stale 1).isNone && (inferCert beyond 1).isNone

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [exercise false false, exercise true false, exercise false true, exercise true true]

end Percolator.Verify.CpiBounds.Examples
