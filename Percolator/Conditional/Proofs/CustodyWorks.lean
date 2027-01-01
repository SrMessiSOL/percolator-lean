import Percolator.Conditional.Audit.CustodyWorks
import Percolator.Conditional.Proofs.Custody
import Percolator.Conditional.Proofs.CustodyWorksTransfer

/-! Both implications for the exact five entries used by the dispatcher. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyWorks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch
open Percolator.Conditional.Custody Percolator.Conditional.Custody.Move
open Percolator.Conditional.Audit.CustodyWorks Percolator.Conditional.Proofs.CustodyMove

private theorem checks {op : UInt8} {coin out : Bool}
    (row : (op, exactly count (Handler.entryPda gate (move op coin out) Err.invalidArgument)
      Err.invalidArgument) ∈ rows)
    (bound : ∀ s t, (move op coin out s t).toUpdateN.Bounded) :
    Checks op (move op coin out) := by
  intro d ok
  have route := Program.routes row
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed route ok) (by decide)
  exact ⟨Handler.entryPda_long d.fits ran,
    d.met_pda_routed (move op coin out) route (fun s => safe op coin out s _) (fun s => bound s _) ok⟩

private theorem sends {op : UInt8} {coin out : Bool}
    (row : (op, exactly count (Handler.entryPda gate (move op coin out) Err.invalidArgument)
      Err.invalidArgument) ∈ rows)
    (bound : ∀ s t, (move op coin out s t).toUpdateN.Bounded) :
    Sends op (move op coin out) (instruction out) := by
  intro d g long met bounded accepted can
  refine CustodyWorksTransfer.works d (move op coin out) (instruction out) (Program.routes row)
    (fun s => safe op coin out s _) (fun s => bound s _) ?_ ?_ ?_ ?_ long bounded accepted (by decide) met can
  · intro s v r p
    cases out <;> rfl
  · intro s p member
    change p ∈ [(position, config), (wallet, vault)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · cases out <;> decide
  · intro s i
    match i with
    | 0 =>
      change position ≠ _ ∧ position ≠ _ ∧ position ≠ _
      cases out <;> decide
    | 1 =>
      change config ≠ _ ∧ config ≠ _ ∧ config ≠ _
      cases out <;> decide

theorem onlyIf : OnlyIf := by
  refine ⟨?_, checks Custody.depositQuoteRow Reads.depositQuoteBounded,
    checks Custody.depositCoinRow Reads.depositCoinBounded, checks Custody.withdrawQuoteRow Reads.withdrawQuoteBounded,
    checks Custody.withdrawCoinRow Reads.withdrawCoinBounded⟩
  intro d ok
  obtain ⟨met, made⟩ := d.met_create_routed openHandler (Program.routes CustodyCreate.row)
    (CustodyCreate.safe _) (Reads.openPositionBounded _) nofun ok
  obtain ⟨v, r, read, plan⟩ := met.reads
  exact ⟨met, (made v r read plan).address⟩

theorem works : Works := by
  refine ⟨?_, sends Custody.depositQuoteRow Reads.depositQuoteBounded,
    sends Custody.depositCoinRow Reads.depositCoinBounded, sends Custody.withdrawQuoteRow Reads.withdrawQuoteBounded,
    sends Custody.withdrawCoinRow Reads.withdrawCoinBounded⟩
  intro d ready can
  exact d.meets_create_routed openHandler (Program.routes CustodyCreate.row) (CustodyCreate.safe _)
    (Reads.openPositionBounded _) (fun _ member => nomatch member) d.opcode.1 ready.1 can

theorem promises : Promises := ⟨onlyIf, works⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.CustodyWorks."

end Percolator.Conditional.Proofs.CustodyWorks
