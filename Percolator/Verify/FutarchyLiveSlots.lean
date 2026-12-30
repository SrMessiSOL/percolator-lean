import Percolator.Verify.FutarchyLiveFrame
import Percolator.Verify.FutarchyDeployed
import Percolator.Futarchy.Proofs.LiveTokens

/-! Exact widths of an exchange's writable slots, including the zero-quantity
    legs. Both signed invocations must use these slots. -/
set_option autoImplicit false
namespace Percolator.Futarchy.GovernanceBridge.LiveFlow
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Live
open LeanSVM.Verify.CallRecord LeanSVM.Verify.HandlerCpiWriteback

set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey} {s t : SvmState} {b : TxSlotBundle c ms sg ix pid ms.length}
  {dirty : List (Fin ms.length)}


def targets : List (Fin Swap.count) :=
  (Swap.specs.filter (fun p => p.2.writable && match p.2.exactSize with
    | some n => decide (n.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat) && n != 88 && n != 144
    | none => false)).map Prod.fst

def Checked (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin Swap.count → Fin ms.length) :=
  ∀ i ∈ targets, metaIsWritable ms (b.key (idx i)) = true ∧
    (b.acct (idx i)).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧ ¬ GovernanceWidth (b.acct (idx i))

theorem checked (b : TxSlotBundle c ms sg ix pid ms.length) (count : Swap.count ≤ ms.length)
    (saw : Saw (trailingInputs c ms sg ix pid (prefixIndex Swap.count count) Swap.count) c ms sg ix pid)
    (sat : ∀ p ∈ Swap.specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex Swap.count count) Swap.count) p.1) :
    Checked b (prefixIndex Swap.count count) := by
  intro i h
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp h
  obtain ⟨mem, test⟩ := List.mem_filter.mp member
  have actual := sat p mem
  simp only [Bool.and_eq_true] at test
  refine ⟨(saw.writable _).symm.trans (actual.writable test.1), ?_⟩
  have valid := test.2
  cases hsize : p.2.exactSize with
  | none => simp [hsize] at valid
  | some n =>
    simp only [hsize, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at valid
    have width := actual.exactSize n hsize
    rw [saw.acct] at width
    let j := prefixIndex Swap.count count p.1
    change UInt64.ofNat (b.acct j).data.size = n at width
    have eq := congrArg UInt64.toNat width
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)] at eq
    refine ⟨Nat.le_trans (Nat.le_of_eq eq) valid.1.1, ?_⟩
    change ¬ (UInt64.ofNat (b.acct j).data.size = 88 ∨ UInt64.ofNat (b.acct j).data.size = 144)
    rw [width]
    exact not_or.mpr ⟨valid.1.2, valid.2⟩

theorem listed (split : Bool) (slot amount : UInt64) :
    ∀ e ∈ ((Swap.claim split).entries () slot amount).list, e.2.1 = true → e.1 ∈ targets := by
  have ok : (((Swap.claim split).entries () slot amount).list.all fun e =>
      !e.2.1 || decide (e.1 ∈ targets)) = true := by
    change (((Swap.claim split).entries () 0 0).list.all fun e =>
      !e.2.1 || decide (e.1 ∈ targets)) = true
    cases split <;> decide
  intro e mem yes
  simpa only [yes, Bool.not_true, Bool.false_or, decide_eq_true_eq] using List.all_eq_true.mp ok _ mem

theorem sized (split : Bool) : Handler.WellSized (Swap.claim split) := by
  refine ⟨?_, fun _ _ _ => ?_, ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  · change (((16 : UInt64) + 7) &&& 0xfffffffffffffff8) = 16
    decide
  · change 9 ≤ (16 : Nat)
    decide
  · change (((904 : UInt64) + 7) &&& 0xfffffffffffffff8) = 904
    decide
  · change 40 + 72 * 12 ≤ (904 : Nat)
    decide
  · change STACK_MEM_LO.toNat + 16 + 0 + 904 ≤ (STACK_MEM_HI - 40).toNat
    decide

theorem compose {a d : Chain} (before : RewardFrame c a) (step : RewardFrame a d) : RewardFrame c d := by
  intro k
  refine ⟨(step k).1.trans (before k).1, fun w => ?_⟩
  have same := (before k).2 w
  exact ((step k).2 (same.symm ▸ w)).trans same

theorem writeback {a d : Chain} {host : VerifyCpiHandler} {linked : List (List UInt8)}
    {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)}
    (dep : Deployed pid Timed.dispatch host linked)
    (pre : RewardFrame c a)
    (small : ∀ k signer, (k, true, signer) ∈ accounts →
      (c.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧ ¬ GovernanceWidth (c.acctOrEmpty k))
    (accepted : AcceptedAll host pid data accounts pid [] a d)
    (outside : ∀ k, (∀ signer, (k, true, signer) ∉ accounts) → d.acctOrEmpty k = a.acctOrEmpty k)
    (inner : ∀ y z, CalleeRan pid Timed.dispatch data accounts y z → RewardFrame y z) :
    RewardFrame c d := by
  obtain ⟨a', y, z, wrote, same, _, nested, holds⟩ := accepted.ran dep
  have frame := inner _ _ nested
  intro k
  by_cases passed : ∃ signer, (k, true, signer) ∈ accounts
  · obtain ⟨signer, mem⟩ := passed
    obtain ⟨size, hidden⟩ := small k signer mem
    have unchanged := wrote.others k (by simp)
    have initial := congrArg (fun v => v.data.length) (same (k, true, signer) mem)
    simp only [CpiAccountSnapshot.of, Array.length_toList] at initial
    have eq : (y.acctOrEmpty k).data.size = (a'.acctOrEmpty k).data.size := initial
    have fit := (frame k).1.trans eq
    have start : (a'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
      rw [unchanged, (pre k).1]
    have written := holds k signer mem fit (start.symm ▸ size)
    have last := congrArg (fun v => v.data.length) written
    simp only [CpiAccountSnapshot.of, Array.length_toList] at last
    exact ⟨last.trans (fit.trans start), fun h => (hidden h).elim⟩
  · rw [outside k (fun signer mem => passed ⟨signer, mem⟩)]
    exact pre k

end Percolator.Futarchy.GovernanceBridge.LiveFlow
