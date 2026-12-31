import Percolator.Conditional.Audit.GovernanceVetoWorks
import LeanSVM.Verify.CallLinked

/-! # Stack space after the burn in instruction 22

The payload and the signer are allocated before the invocation's own
tables. Neither writing those tables nor returning from the syscall
allocates another frame. This leaves space for the cancellation.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.ReachableStack
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceVetoWorks (BeforeCalls)

private def Stack {α : Type} (a b : Ptr) (m : SolanaM α) : Prop :=
  ∀ s v t, m s = .ok v t → s.stackSp = a → t.stackSp = b

variable {a b z : Ptr}

private theorem seq {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (first : Stack a b m) (rest : ∀ v, Stack b z (k v)) : Stack a z (m >>= k) := by
  intro s v t run start
  obtain ⟨x, w, one, two⟩ := (bind_ok_iff ..).mp run
  exact rest x w v t two (first s x w one start)

private theorem reserve (n : UInt64) (aligned : ((n + 7) &&& 0xfffffffffffffff8) = n) :
    Stack a (a - n) (stackAlloc n) := by
  intro s v t run start
  obtain ⟨eq, rfl⟩ := (stackAlloc_ok_iff ..).mp run
  rw [aligned, start] at eq
  exact eq

private theorem metas (p : Ptr) (es : List MetaEntry) : Stack a a (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact fun _ _ _ run sp => by cases run; exact sp
  | cons e es ih =>
    exact seq (fun _ _ _ run sp => by cases (writeMeta_ok run).2; exact sp)
      fun _ => ih (p + 16)

private theorem infos (p : Ptr) (views : List AccountView) : Stack a a (writeInfosList p views) := by
  induction views generalizing p with
  | nil => exact fun _ _ _ run sp => by cases run; exact sp
  | cons v vs ih =>
    exact seq (fun _ _ _ run sp => by cases run; exact sp) fun _ => ih (p + 56)

private theorem instruction (ip program mp n dp len : UInt64) :
    Stack a a (CPI.writeInstruction ip program mp n dp len) :=
  fun _ _ _ run sp => by cases run; exact sp

private theorem invoke (args : CpiCallArgs) :
    Stack a a (sysInvokeSignedC args.ixPtr args.infosPtr args.infosLen args.seedsPtr
      args.seedsLen >>= fun rc => SolanaM.require (rc == 0) rc) := by
  intro s v t run sp
  cases v
  obtain ⟨_, _, _, _, _, kept, _⟩ := sysInvokeSignedC_ok0_elim
    args.ixPtr args.infosPtr args.infosLen args.seedsPtr args.seedsLen s t
    (cpi_require_rc0_elim (err := id) run)
  exact kept.trans sp

private theorem signed (program : AccountView) (ix : LeanSVM.ByteSlice) (entries : List MetaEntry)
    (views : List AccountView) (groups n : Ptr) :
    Stack a (a - 256) (invokeSigned 256 program ix entries views groups n) :=
  seq (reserve 256 (by decide)) fun buf =>
    seq (seq (infos _ _) fun _ => seq (metas _ _) fun _ => instruction _ _ _ _ _ _)
      fun _ => invoke (callArgs buf entries views groups n)

private theorem packet (ix : IxBytes) (buf off : UInt64) {done : SolanaM Unit}
    (rest : Stack a b done) : Stack a b (ix.emit buf off done) := by
  rw [ix.valid]
  induction ix.atoms generalizing off with
  | nil => exact rest
  | cons x xs ih =>
    unfold writeIxAtoms
    refine seq (b := a) ?_ fun _ => ih _
    intro _ _ _ run sp
    cases x <;> cases run <;> exact sp

private theorem signature {ι : Type} (sig : PdaSigner ι) (p : Query.Cursor ι) :
    Stack (STACK_MEM_HI - 184 - 16) (STACK_MEM_HI - 184 - 16 - 160)
      ((CallSigner.checked sig).write p) := by
  intro s group t run sp
  obtain ⟨g, w, wrote, depth, _⟩ := (CallSigner.checked sig).write_spec p s (by
    rw [sp]
    change STACK_MEM_LO.toNat + 160 ≤ (STACK_MEM_HI - 184 - 16).toNat ∧
      (STACK_MEM_HI - 184 - 16).toNat ≤ STACK_MEM_HI.toNat
    decide)
  rw [wrote] at run
  cases run
  rw [sp] at depth
  exact depth

private theorem burn {ι : Type} (dst : TargetKey ι) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (sig : PdaSigner ι) (p : Query.Cursor ι) (err : UInt64) :
    Stack (STACK_MEM_HI - 184) (STACK_MEM_HI - 184 - 16 - 160 - 256)
      (invokeBoundExt dst 256 16 program ix entries (some (.checked sig)) p err) := by
  have body (ixBuf groups n : UInt64) := signed (a := STACK_MEM_HI - 184 - 16 - 160)
    program ⟨ixBuf, ix.len⟩ (toMetaEntries p entries.list) (toAccountViews p entries.list) groups n
  refine seq (b := STACK_MEM_HI - 184) (fun _ _ _ run sp => ?_) fun _ =>
    seq (reserve 16 (by decide)) fun ixBuf => packet _ _ _ (seq (signature sig p) fun groups => ?_)
  · rw [((requireProgTarget_ok_iff ..).mp run).1]
    exact sp
  · have last := body ixBuf groups 1
    rw [← invokeBody_eq_invokeSigned 256 program ixBuf ix.len entries groups 1 p] at last
    exact last

theorem room (d : Call) (s : Challenge.State) (r : Close.Result) (before mid : SvmState)
    (prepared : BeforeCalls d s r before)
    (run : burnCall.toAfterSigned (gate.signer d.inputs) s d.c.slot r
      (trailingCursor (canonical d.fits d.pid) (prefixIndex count d.enough) count) before = .ok () mid) :
    STACK_MEM_LO.toNat + 360 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  let p := trailingCursor (canonical (ix := d.ix) (sg := d.sg) d.fits d.pid) (prefixIndex count d.enough) count
  have sp := burn burnCall.target (p.slot burnCall.progSlot) (burnCall.data s d.c.slot r)
    (burnCall.entries s d.c.slot r) (gate.signer d.inputs) p burnCall.err before () mid run
    prepared.2.2.2.2.1
  rw [sp]
  decide

end Percolator.Conditional.Proofs.ReachableStack
