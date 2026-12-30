import Percolator.Verify.CpiBoundsLayout
import LeanSVM.Compiler.DataLenBoundsVCTest

/-!
# Explicit account bounds for the PDA seed descriptors used by futarchy

The pinned statement predicate does not cover these host reads. The
executable predicate below inspects actual register arguments and memory
at a syscall. It checks a 144-byte buffer, its seed descriptors and
payloads, the program id and output pointers. The current data length
is re-read for the stored bump at data offset 4.
-/
set_option autoImplicit false
namespace Percolator.Verify.CpiBounds.Pda
open LeanSVM.Compiler.DataLenBounds
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Mem := UInt64 → UInt8
abbrev Args := UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def ptr (m : Mem) (base : UInt64) (j : Nat) := loadBytes m (base + UInt64.ofNat (16*j)) .b8
def len (m : Mem) (base : UInt64) (j : Nat) :=
  (loadBytes m (base + UInt64.ofNat (16*j+8)) .b8).toNat

def SeedSafe (l : DataLenLayout) (m : Mem) (base : UInt64) (j : Nat) : Prop :=
  0 < len m base j → AccountDataAccessInBounds (l.liveRegions m)
    (ptr m base j) (len m base j)

def Buffer (p : UInt64) : Prop :=
  0x200000000 ≤ p.toNat ∧ p.toNat + 144 ≤ stackCell.toNat

instance (p : UInt64) : Decidable (Buffer p) := by unfold Buffer; infer_instance

def bufferFields (m : Mem) (base key : UInt64) : Bool :=
  decide (ptr m base 0 = base + 112 ∧ len m base 0 = 4 ∧
    ptr m base 1 = key + 8 ∧ len m base 1 = 32 ∧
    len m base 2 = 0 ∧ len m base 3 = 0)

def bump (l : DataLenLayout) (m : Mem) (base : UInt64) : Bool :=
  match l.slots[0]? with
  | none => false
  | some s => decide (ptr m base 4 = s.dataPtr + 4 ∧ len m base 4 = 1 ∧ 5 ≤ s.curDataLen m)

def check (l : DataLenLayout) (m : Mem) (find : Bool) (keySlot : Nat) (args : Args) : Bool :=
  let (base, count, program, out, bumpOut) := args
  match l.slots[keySlot]? with
  | none => false
  | some s =>
    decide (Buffer base ∧ program = l.ixBase + UInt64.ofNat l.ixLen ∧ out = base + 80) &&
    bufferFields m base s.basePtr &&
    (if find then decide (count = 4 ∧ bumpOut = base + 116)
     else decide (count = 5) && bump l m base)

def Safe (l : DataLenLayout) (m : Mem) (find : Bool) (args : Args) : Prop :=
  let (base, count, program, out, bumpOut) := args
  let valid := AccountDataAccessInBounds (l.liveRegions m)
  valid base (16 * count.toNat) ∧ valid program 32 ∧ valid out 32 ∧
    (find = true → valid bumpOut 1) ∧ (∀ j < count.toNat, SeedSafe l m base j)

variable {l : DataLenLayout} {base : UInt64} {m : Mem}

theorem scratch (h : Buffer base) : Spans.Span l base 144 := by
  intro mem d w _ fits
  apply access_in_bounds_below_acc
  have cell : stackCell.toNat = 8590196728 := by decide
  have limit : ACC_MEM_LO.toNat = 17179869184 := by decide
  unfold Buffer at h
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stored (live : l.LiveBoundsIntact m) (ok : bump l m base = true) :
    SeedSafe l m base 4 := by
  unfold bump at ok
  split at ok
  · cases ok
  next s eq =>
    obtain ⟨address, length, enough⟩ := of_decide_eq_true ok
    intro _
    rw [address, length]
    have top := l.hProgNW
    have room := l.hIxDisj s (List.mem_of_getElem? eq)
    have data := s.dataPtr_toNat
    have four : (4 : UInt64).toNat = 4 := rfl
    apply access_in_bounds_of_slot live eq
    · rw [UInt64.toNat_add, four, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [UInt64.toNat_add, four, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem shared {i : Nat} {s : SlotLayout} (slot : l.slots[i]? = some s)
    (buf : Buffer base) (ok : bufferFields m base s.basePtr = true) :
    ∀ j < 4, SeedSafe l m base j := by
  unfold bufferFields at ok
  obtain ⟨p0, n0, p1, n1, n2, n3⟩ := of_decide_eq_true ok
  intro j lim pos
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [p0, n0]
    exact scratch buf m 112 4 (by decide) (by decide)
  · rw [p1, n1]
    exact Spans.header slot m 8 32 (by decide) (by decide)
  · omega
  · omega

theorem sound {find : Bool} {keySlot : Nat} {args : Args}
    (live : l.LiveBoundsIntact m) (ok : check l m find keySlot args = true) :
    Safe l m find args := by
  obtain ⟨base, count, program, out, bumpOut⟩ := args
  simp only [check] at ok
  cases slot : l.slots[keySlot]? with
  | none => simp [slot] at ok
  | some s =>
    simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨buf, prog, output⟩, fields⟩, mode⟩ := ok
    have common := shared slot buf fields
    subst program out
    have progOK := Spans.programId l m 0 32 (by decide) (by decide)
    rw [UInt64.add_zero] at progOK
    have scratchOK := scratch (l := l) buf m
    have table (n : Nat) (small : n ≤ 144) :
        AccountDataAccessInBounds (l.liveRegions m) base n := by
      apply access_in_bounds_below_acc
      have cell : stackCell.toNat = 8590196728 := by decide
      have limit : ACC_MEM_LO.toNat = 17179869184 := by decide
      unfold Buffer at buf
      omega
    cases find
    · change (decide (count = 5) && bump l m base) = true at mode
      obtain ⟨hCount, hBump⟩ := Bool.and_eq_true_iff.mp mode
      have eq : count = 5 := of_decide_eq_true hCount
      subst count
      refine ⟨table _ (by decide), progOK, scratchOK 80 32 (by decide) (by decide),
        (by intro h; cases h), ?_⟩
      intro j hj
      change j < 5 at hj
      by_cases k : j = 4
      · exact k.symm ▸ stored live hBump
      · exact common j (by omega)
    · change decide (count = 4 ∧ bumpOut = base + 116) = true at mode
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true mode
      exact ⟨table _ (by decide), progOK, scratchOK 80 32 (by decide) (by decide),
        fun _ => scratchOK 116 1 (by decide) (by decide), common⟩

/-- No evaluation of the PDA itself is needed for the memory claim. -/
theorem atCall {st : IRState} {find : Bool} {i : Nat} {regs : Array VReg}
    (live : l.LiveBoundsIntact st.mem)
    (ok : check l st.mem find i (evalCallArgs st regs) = true) :
    Safe l st.mem find (evalCallArgs st regs) := sound live ok

section Examples
open LeanSVM.Compiler.DataLenBounds.Tests

private def fixture (n : UInt8) : Mem := fun addr =>
  if addr == ACC_MEM_LO + 88 then n
  else if addr == 0x200030000 then 112
  else if addr == 0x200030002 then 3
  else if addr == 0x200030004 then 2
  else if addr == 0x200030008 then 4
  else if addr == 0x200030010 then 16
  else if addr == 0x200030014 then 4
  else if addr == 0x200030018 then 32
  else if addr == 0x200030040 then 100
  else if addr == 0x200030044 then 4
  else if addr == 0x200030048 then 1
  else 0

private def exampleArgs (count : UInt64) : Args :=
  (0x200030000, count, sampleLayout1.ixBase, 0x200030050, 0x200030074)

/-- The reserved span is identical in all cases. The fifth byte is a live
    read only for the stored bump, never for a bump search. -/
theorem bumpBoundary :
    check sampleLayout1 (fixture 5) false 0 (exampleArgs 5) = true ∧
    check sampleLayout1 (fixture 4) false 0 (exampleArgs 5) = false ∧
    check sampleLayout1 (fixture 0) true 0 (exampleArgs 4) = true ∧
    check sampleLayout1 (fixture 5) true 0 (exampleArgs 5) = false := by
  decide

end Examples
end Percolator.Verify.CpiBounds.Pda
