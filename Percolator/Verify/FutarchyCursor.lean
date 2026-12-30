import LeanSVM.Compiler.DataLenBoundsWalkSound
import LeanSVM.Input

/-!
# Serialized account traversal before the first CPI

The optimized dispatcher follows the account count to the instruction
length word. The lemmas here concern full slots in the compiler's existing
`DataLenLayout`. Its initial header premise explicitly rules out duplicate
stubs. Each read is checked against live SIMD-0460 account regions.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Cursor

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler.Proofs LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.CompileProofs

/-- The stride used when the marker denotes a full slot. -/
def advance (mem : UInt64 → UInt8) (p : UInt64) : UInt64 :=
  p + ((loadBytes mem (p + ABI.accDataLenOffset) .b8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask)

/-- Zero accounts put the length word immediately after the count. -/
theorem first (layout : DataLenLayout) : AtBoundary layout 0 (layout.inputBase + 8) := by
  by_cases h : 0 < layout.slots.length
  · have at0 := List.getElem?_eq_getElem h
    exact Or.inl ⟨_, at0, (layout.hSlot0 _ at0).symm⟩
  · have empty : layout.slots.length = 0 := by omega
    refine Or.inr ⟨empty.symm, ?_⟩
    rw [layout.ixBase_of_empty empty]
    have add : layout.inputBase + 16 = (layout.inputBase + 8) + 8 := by
      rw [UInt64.add_assoc]
      rfl
    rw [add, UInt64.add_sub_cancel]

/-- The last boundary is the instruction length, never a further slot. -/
theorem finish {layout : DataLenLayout} {p : UInt64}
    (atEnd : AtBoundary layout layout.slots.length p) : p = layout.ixBase - 8 := by
  rcases atEnd with ⟨_, slot, _⟩ | ⟨_, eq⟩
  · have := (List.getElem?_eq_some_iff.mp slot).1
    omega
  · exact eq

/-- Both header loads stay outside every reserved account-data span.
    The slot's own header determines the next boundary, including the last. -/
theorem step {layout : DataLenLayout} {mem : UInt64 → UInt8} {i : Nat} {p : UInt64}
    (headers : layout.InitHeadersIntact mem)
    (atSlot : AtBoundary layout i p) (before : i < layout.slots.length) :
    AccountDataAccessInBounds (layout.liveRegions mem) p 1 ∧
    AccountDataAccessInBounds (layout.liveRegions mem) (p + ABI.accDataLenOffset) 8 ∧
    loadBytes mem p .b1 = 255 ∧ AtBoundary layout (i + 1) (advance mem p) := by
  rcases atSlot with ⟨s, slot, rfl⟩ | ⟨last, _⟩
  · obtain ⟨size, marker⟩ := headers s (List.mem_of_getElem? slot)
    have off : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      have nw := s.hNoWrap
      rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
    refine ⟨access_in_bounds_of_header slot (Nat.le_refl _) (by omega),
      access_in_bounds_of_header slot (by omega) (by omega), marker, ?_⟩
    unfold advance
    rw [size]
    exact atBoundary_succ slot
  · omega

/-- Both framing words are outside every reserved account-data span. -/
theorem framing (layout : DataLenLayout) (mem : UInt64 → UInt8) :
    AccountDataAccessInBounds (layout.liveRegions mem) layout.inputBase 8 ∧
    AccountDataAccessInBounds (layout.liveRegions mem) (layout.ixBase - 8) 8 := by
  constructor
  · apply access_in_bounds_of_disjoint
    intro s hs
    left
    rw [s.dataPtr_toNat]
    have := layout.hInputDisj s hs
    omega
  · apply access_in_bounds_of_disjoint
    intro s hs
    right
    rw [s.dataPtr_toNat, layout.ixBase_sub_toNat]
    have := layout.hIxDisj s hs
    omega

/-- Boundary reached after a prefix of the walk. -/
def walk (mem : UInt64 → UInt8) (p : UInt64) : Nat → UInt64
  | 0 => p
  | n + 1 => advance mem (walk mem p n)

theorem walk_boundary {layout : DataLenLayout} {mem : UInt64 → UInt8} {i n : Nat} {p : UInt64}
    (headers : layout.InitHeadersIntact mem) (start : AtBoundary layout i p)
    (room : i + n ≤ layout.slots.length) :
    AtBoundary layout (i + n) (walk mem p n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    exact (step headers (ih (by omega)) (by omega)).2.2.2

/-- Every prefix below the count gives two permitted loads and a full-slot marker.
    Walking the entire count returns the exact address of the length word. -/
theorem scan {layout : DataLenLayout} {mem : UInt64 → UInt8}
    (headers : layout.InitHeadersIntact mem) :
    (∀ n < layout.slots.length,
      let p := walk mem (layout.inputBase + 8) n
      AccountDataAccessInBounds (layout.liveRegions mem) p 1 ∧
      AccountDataAccessInBounds (layout.liveRegions mem) (p + ABI.accDataLenOffset) 8 ∧
      loadBytes mem p .b1 = 255) ∧
    walk mem (layout.inputBase + 8) layout.slots.length = layout.ixBase - 8 := by
  constructor
  · intro n hn
    have bound := walk_boundary (n := n) headers (first layout) (by omega)
    obtain ⟨byte, size, marker, _⟩ := step headers bound (by omega)
    exact ⟨byte, size, marker⟩
  · apply finish
    simpa only [Nat.zero_add] using
      walk_boundary (n := layout.slots.length) headers (first layout) (by omega)

/-- The source helper reads the same eight bytes as the IR's little-endian load. -/
theorem nextCursor {layout : DataLenLayout} {s : SvmState} {i : Nat} {p : UInt64}
    (headers : layout.InitHeadersIntact s.mem)
    (atSlot : AtBoundary layout i p) (before : i < layout.slots.length) :
    AccountView.nextCursor p s = .ok (advance s.mem p) s := by
  have marker := (step headers atSlot before).2.2.1
  have full : s.mem p = ABI.nonDupMarker := by
    apply UInt8.toNat_inj.mp
    have same : (s.mem p).toUInt64.toNat = (s.mem p).toNat := by simp
    rw [← same]
    exact congrArg UInt64.toNat marker
  rw [AccountView.nextCursor_exact, ite_eq_left full, svmState_readU64_eq_loadBytes]
  rfl

/-- The actual helper recursion stops at that address with unchanged memory. -/
theorem skip {layout : DataLenLayout} {s : SvmState} {i : Nat} {p remaining : UInt64}
    (headers : layout.InitHeadersIntact s.mem)
    (start : AtBoundary layout i p) (count : i + remaining.toNat = layout.slots.length) :
    Input.skipAccounts p remaining s = .ok (layout.ixBase - 8) s := by
  generalize left : remaining.toNat = n at count
  induction n generalizing i p remaining with
  | zero =>
    have zero : remaining = 0 := UInt64.toNat_inj.mp left
    have last : i = layout.slots.length := by omega
    have endAt := finish (layout := layout) (p := p) (last ▸ start)
    subst remaining
    unfold Input.skipAccounts
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure, endAt]
  | succ n ih =>
    have nonzero : remaining ≠ 0 := by
      intro eq
      subst remaining
      cases left
    have one : (1 : UInt64).toNat = 1 := rfl
    have sub : (remaining - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [one]; omega)), one]
      omega
    have before : i < layout.slots.length := by omega
    rw [Input.skipAccounts]
    simp only [nonzero, ↓reduceDIte, Bind.bind, SolanaM.bind, nextCursor headers start before]
    exact ih (step headers start before).2.2.2 sub (by omega)

/-- Reading the real serialized count and length yields the instruction slice
    and program address used by the one-pointer dispatcher. -/
theorem parse {layout : DataLenLayout} {s : SvmState}
    (headers : layout.InitHeadersIntact s.mem) (words : layout.IxHeadersIntact s.mem) :
    Input.parseIxOnly layout.inputBase s =
      .ok (UInt64.ofNat layout.slots.length, layout.inputBase + 8,
        { ptr := layout.ixBase, len := UInt64.ofNat layout.ixLen },
        layout.ixBase + UInt64.ofNat layout.ixLen) s := by
  have count : 0 + (UInt64.ofNat layout.slots.length).toNat = layout.slots.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hNumLt, Nat.zero_add]
  have ran := skip headers (first layout) count
  simp only [Input.parseIxOnly, Input.numAccounts, Input.firstAccount, rawLoadU64,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, svmState_readU64_eq_loadBytes,
    words.1, ran, words.2, UInt64.sub_add_cancel]

end Percolator.Futarchy.Cursor
