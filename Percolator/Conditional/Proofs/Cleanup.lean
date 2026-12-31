import Percolator.Conditional.Audit.Cleanup
import Percolator.Conditional.Proofs.Records
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.ReadProofs

/-! # Permissionless close and rent return after settlement -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.Cleanup
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.Query
open Percolator.Conditional.Cleanup
open Percolator.Conditional.Audit.Cleanup

private theorem ticketRow : ((29 : UInt8), exactly CloseTicket.count
    (Handler.entry (fun now => (closeTicketBase now).closes 0 CloseTicket.payer)
      getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : Percolator.Conditional.closeTicket = exactly CloseTicket.count
      (Handler.entry (fun now => (closeTicketBase now).closes 0 CloseTicket.payer)
        getClockSlot Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem bookRow : ((30 : UInt8), exactly CloseBook.count
    (Handler.entry (fun now => (closeBookBase now).closes 0 CloseBook.payer)
      getClockSlot Err.invalidArgument) Err.invalidArgument) ∈ rows := by
  have eq : Percolator.Conditional.closeBook = exactly CloseBook.count
      (Handler.entry (fun now => (closeBookBase now).closes 0 CloseBook.payer)
        getClockSlot Err.invalidArgument) Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← eq]
  simp [rows]

private theorem ticketSafe (t : UInt64) : (closeTicketBase t).toUpdateN.Safe := by
  dsl_safe closeTicketBase t

private theorem bookSafe (t : UInt64) : (closeBookBase t).toUpdateN.Safe := by
  dsl_safe closeBookBase t

private theorem ticketOwned (t : UInt64) (i : Fin 2) :
    ∃ p ∈ (closeTicketBase t).specs, p.1 = (closeTicketBase t).targets i ∧ p.2.owner = .program := by
  match i with
  | 0 => exact ⟨_, List.Mem.head _, rfl, rfl⟩
  | 1 => exact ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩

private theorem ticketAccounts (d : Receipt) :
    (∀ p ∈ (closeTicketBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [closeTicketBase, Ticket.account, Ticket.accountOf, Book.account, Book.accountOf,
    Session.account, Session.accountOf]
  exact Iff.rfl

private theorem bookAccounts (d : Ledger) :
    (∀ p ∈ (closeBookBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔ d.Accounts := by
  spec_facts [closeBookBase, Book.account, Book.accountOf, Session.account, Session.accountOf]
  exact Iff.rfl

private theorem ticketRead (d : Receipt) (v : Order) :
    (closeTicketBase d.c.slot).read.eval d.inputs = .ok v ↔ d.Linked ∧ d.order = v := by
  unfold Receipt.Linked
  rw [← d.ix_size_iff 1 (by decide)]
  query_ok [closeTicketBase, Ticket.q.payer, Ticket.q.book, Book.q.decision, Session.eval_q.outcome,
    Ticket.eval_q.done, Ticket.eval_q.buy, Ticket.eval_q.lots, Book.eval_q.totalBid, Book.eval_q.totalAsk]
  constructor
  · rintro ⟨one, paid, ticket, book, final_, done, rfl⟩
    exact ⟨⟨one, paid, ticket, book, final_, done⟩, rfl⟩
  · rintro ⟨⟨one, paid, ticket, book, final_, done⟩, rfl⟩
    exact ⟨one, paid, ticket, book, final_, done, rfl⟩

private theorem bookRead (d : Ledger) :
    (closeBookBase d.c.slot).read.eval d.inputs = .ok () ↔ d.Empty := by
  unfold Ledger.Empty
  rw [← d.ix_size_iff 1 (by decide)]
  query_ok [closeBookBase, Book.q.payer, Book.q.decision, Session.eval_q.outcome,
    Book.eval_q.totalBid, Book.eval_q.totalAsk]
  exact Iff.rfl

private theorem subtracted {a b c : UInt64} :
    (Scalar.sub a b).eval = .ok c ↔ b ≤ a ∧ a - b = c := by
  change (if b ≤ a then Except.ok (a - b) else .error Err.arithmeticOverflow) = .ok c ↔ _
  split
  · next le => simp [le]
  · next gt => simp [gt]

private def remaining (d : Receipt) : Totals :=
  ⟨d.book.before.totalBid - d.bidLots, d.book.before.totalAsk - d.askLots⟩

private theorem plan (d : Receipt) (r : Totals) :
    (subtract d.order).eval = .ok r ↔
    (d.ticket.before.buy ≤ 1 ∧ 0 < d.ticket.before.lots) ∧
    d.bidLots ≤ d.book.before.totalBid ∧ d.askLots ≤ d.book.before.totalAsk ∧ remaining d = r := by
  simp only [subtract, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, exists_unit,
    subtracted, Bool.and_eq_true, Receipt.order, beq_iff_eq]
  constructor
  · rintro ⟨args, bids, ⟨buy, rfl⟩, asks, ⟨sell, rfl⟩, rfl⟩
    exact ⟨⟨of_decide_eq_true args.1, of_decide_eq_true args.2⟩, buy, sell, rfl⟩
  · rintro ⟨args, buy, sell, rfl⟩
    exact ⟨⟨decide_eq_true args.1, decide_eq_true args.2⟩, _, ⟨buy, rfl⟩, _, ⟨sell, rfl⟩, rfl⟩

private theorem ticketAllowed (d : Receipt) : d.ok ↔ d.Allowed := by
  constructor
  · intro ok
    obtain ⟨⟨n, distinct, specs, v, r, read, computed⟩, room⟩ :=
      d.met_closes_routed closeTicketBase 0 CloseTicket.payer (Program.routes ticketRow)
        (ticketSafe _) (Reads.closeTicketBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
        ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl⟩
        (by change (0 : Fin 4) ≠ 3; decide) (fun _ _ _ => rfl) (ticketOwned _) ok
    obtain ⟨linked, rfl⟩ := (ticketRead d v).mp read
    obtain ⟨args, buy, sell, _⟩ := (plan d r).mp computed
    exact ⟨n, distinct, (ticketAccounts d).mp specs, linked, args, buy, sell, room⟩
  · rintro ⟨n, distinct, accounts, linked, args, buy, sell, room⟩
    refine d.meets_closes_routed closeTicketBase 0 CloseTicket.payer (Program.routes ticketRow)
      (ticketSafe _) (Reads.closeTicketBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
      ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl⟩
      (by change (0 : Fin 4) ≠ 3; decide) (fun _ _ _ => rfl) (ticketOwned _) ?_
      (Nat.le_of_eq linked.1.symm)
      ⟨n, distinct, (ticketAccounts d).mpr accounts, d.order, remaining d,
       (ticketRead d _).mpr ⟨linked, rfl⟩, (plan d _).mpr ⟨args, buy, sell, rfl⟩⟩ room
    intro p listed
    change p ∈ [(CloseTicket.ticket, CloseTicket.book)] at listed
    obtain rfl := List.mem_singleton.mp listed
    decide

private theorem bookAllowed (d : Ledger) : d.ok ↔ d.Allowed := by
  constructor
  · intro ok
    obtain ⟨⟨n, distinct, specs, ⟨⟩, _, read, _⟩, room⟩ :=
      d.met_closes_routed closeBookBase 0 CloseBook.payer (Program.routes bookRow)
        (bookSafe _) (Reads.closeBookBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
        ⟨_, .tail _ (.tail _ (.head _)), rfl, rfl⟩
        (by change (0 : Fin 3) ≠ 2; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩) ok
    exact ⟨n, distinct, (bookAccounts d).mp specs, (bookRead d).mp read, room⟩
  · rintro ⟨n, distinct, accounts, empty, room⟩
    exact d.meets_closes_routed closeBookBase 0 CloseBook.payer (Program.routes bookRow)
      (bookSafe _) (Reads.closeBookBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
      ⟨_, .tail _ (.tail _ (.head _)), rfl, rfl⟩
      (by change (0 : Fin 3) ≠ 2; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩)
      (fun _ listed => (List.not_mem_nil listed).elim)
      (Nat.le_of_eq empty.1.symm)
      ⟨n, distinct, (bookAccounts d).mpr accounts, (), (), (bookRead d).mpr empty, rfl⟩ room

theorem bookEffect : Ledger.Effect := by
  intro d ok
  obtain ⟨_, _, ⟨⟨_, record⟩, _⟩, _⟩ := (bookAllowed d).mp ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Program.routes bookRow) ok) (by decide)
  obtain ⟨closed, paid, sum, only, _⟩ := Handler.closes_effect closeBookBase 0 CloseBook.payer
    d (bookSafe _) (Reads.closeBookBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, .tail _ (.tail _ (.head _)), rfl, rfl⟩ (by change (0 : Fin 3) ≠ 2; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran
  obtain ⟨_, _, first, _⟩ := Handler.ran_closes closeBookBase 0 CloseBook.payer
    (bookSafe _) (Reads.closeBookBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, .tail _ (.tail _ (.head _)), rfl, rfl⟩ (by change (0 : Fin 3) ≠ 2; decide) d.fits ran
  obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, _, calls⟩ := first
  obtain ⟨_, _, _, _, _, _, _, _, silent, _⟩ := Handler.ran_no_call closeBookBase
    (bookSafe _) (Reads.closeBookBounded _) (fun _ _ _ => rfl) d.fits same stack now none run (by decide)
  exact ⟨calls.symm.trans silent, closed Book.readBytes, sum, paid, only⟩

/-- Data-only writes preserve lengths, including a write to the book
    immediately before the SDK closes the ticket. -/
private theorem lengthKept {c c₁ : Chain} {pid : Pubkey} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c c₁ pid writes) (funded : ∀ p ∈ writes, (c.acctOrEmpty p.1).lamports ≠ 0)
    (q : Pubkey) : Handler.InLimit c c₁ q := by
  unfold Handler.InLimit
  by_cases listed : q ∈ writes.map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    have held := funded p member
    cases found : c.accts p.1 with
    | none =>
      unfold Chain.acctOrEmpty at held
      rw [found] at held
      exact absurd rfl held
    | some a =>
      unfold Chain.acctOrEmpty
      rw [wrote.written p member a found, found]
      have size : (afterWrites a p.2).size = a.data.size :=
        ((Contract.words Pubkey.zero p.2).metadata (fun _ => a) Pubkey.zero).2.2.2
      exact Nat.le_trans (Nat.le_of_eq size) (Nat.le_add_right _ _)
  · rw [wrote.others q listed]
    exact Nat.le_add_right _ _

open Percolator.Conditional.Cleanup.CloseTicket in
private def updates (d : Receipt) : List (Pubkey × Contract.Words) :=
  [(d.key ticket, []), (d.key book,
    (Book.set [.totalBid (remaining d).bids, .totalAsk (remaining d).asks]).words)]

open Percolator.Conditional.Cleanup.CloseTicket in
private theorem ranTicket (d : Receipt) (ok : d.ok) :
    d.calls = [] ∧ ∃ c₁, Wrote d.c c₁ d.pid (updates d) ∧
      Handler.ClosedInto d.c c₁ d.committed (d.key ticket) (d.key payer) := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Program.routes ticketRow) ok) (by decide)
  obtain ⟨c₁, _, first, shut⟩ := Handler.ran_closes closeTicketBase 0 payer
    (ticketSafe _) (Reads.closeTicketBounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl⟩ (by change (0 : Fin 4) ≠ 3; decide) d.fits ran
  obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, rfl, calls⟩ := first
  obtain ⟨_, v, r, _, _, _, read, computed, silent, wrote⟩ := Handler.ran_no_call closeTicketBase
    (ticketSafe _) (Reads.closeTicketBounded _) (fun _ _ _ => rfl) d.fits same stack now none run (by decide)
  obtain ⟨_, rfl⟩ := (ticketRead d v).mp read
  obtain ⟨_, _, _, rfl⟩ := (plan d r).mp computed
  exact ⟨calls.symm.trans silent, _, wrote, shut⟩

open Percolator.Conditional.Cleanup.CloseTicket in
theorem ticketEffect : Receipt.Effect := by
  intro d ok
  obtain ⟨n, distinct, ⟨⟨_, receipt⟩, ⟨_, ledger⟩, _⟩, _, _, buy, sell, _⟩ := (ticketAllowed d).mp ok
  obtain ⟨silent, c₁, wrote, shut⟩ := ranTicket d ok
  have live : ∀ p ∈ updates d, (d.c.acctOrEmpty p.1).lamports ≠ 0 := by
    intro p listed
    simp only [updates, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact receipt.1
    · exact ledger.1
  have frame : WroteBut d.c d.committed d.pid (updates d) [d.key ticket, d.key payer] := by
    refine WroteBut.of_agree wrote ?_ (shut.slot.trans wrote.slot)
    intro q out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact shut.others _ out.1 out.2 (lengthKept wrote live _)
  have apart : d.key book ∉ [d.key ticket, d.key payer] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
  have noPayer : d.key payer ∉ (updates d).map Prod.fst := by
    simp only [updates, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n distinct (by decide), d.apart_of_distinct n distinct (by decide)⟩
  have newPayer := shut.dest (lengthKept wrote live _)
  rw [wrote.others _ noPayer] at newPayer
  obtain ⟨closed, amount⟩ := Handler.ClosedInto.closed d shut ticket Ticket.readBytes rfl
  rw [Handler.Wrote.lamports wrote live, Handler.Wrote.lamports wrote live] at amount
  have funded : (d.committed.acctOrEmpty (d.key payer)).lamports ≠ 0 := by
    intro zero
    have paid : (d.c.acctOrEmpty (d.key ticket)).lamports ≠ 0 := receipt.1
    rw [zero, UInt64.toNat_zero] at amount
    exact paid (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
  have stayed := d.after_acct ok (.inl funded)
  let fields : List Book.Put := [.totalBid (remaining d).bids, .totalAsk (remaining d).asks]
  have listed : (d.key book, (Book.set fields).words) ∈ updates d := List.Mem.tail _ (List.Mem.head _)
  have bytes : d.book.new.data = DslLifecycle.applyWordsBytes d.book.old.data (Book.set fields).words :=
    (congrArg ChainAcct.data (d.newData ok frame listed apart ledger.1 Book.readBytes)).trans
      (TypedRecord.afterWrites_eq _ _)
  have changed : d.book.after =
      { d.book.before with totalBid := (remaining d).bids, totalAsk := (remaining d).asks } := by
    change Book.readBytes d.book.new.data = _
    rw [bytes]
    exact Book.readBytes_set _ fields (Nat.le_of_eq ledger.2.2.1.symm)
  refine ⟨silent, closed, ?_, ?_, ?_, d.onlyData ok frame listed apart ledger.1 Book.readBytes, ?_, ?_, ?_⟩
  · exact (congrArg (fun a => a.lamports.toNat) stayed).trans amount
  · change d.after.acctOrEmpty (d.key payer) =
      { d.c.acctOrEmpty (d.key payer) with lamports := (d.after.acctOrEmpty (d.key payer)).lamports }
    rw [stayed]
    exact newPayer
  · refine d.onlyChanges frame ?_ ?_
    · intro p mem
      simp only [updates, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_cons_self
      · exact .tail _ (.head _)
    · intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ (.head _))
  · rw [changed]
    change (d.book.before.totalBid - d.bidLots).toNat + d.bidLots.toNat = d.book.before.totalBid.toNat
    rw [UInt64.toNat_sub_of_le _ _ buy, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp buy)]
  · rw [changed]
    change (d.book.before.totalAsk - d.askLots).toNat + d.askLots.toNat = d.book.before.totalAsk.toNat
    rw [UInt64.toNat_sub_of_le _ _ sell, Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp sell)]
  · rw [changed]

theorem promises : Promises := by
  have receipts : Receipt.ExactlyThisManyAccounts :=
    Attempt.exactlyOf (inner := Handler.entry Percolator.Conditional.Cleanup.closeTicket
      getClockSlot Err.invalidArgument) (tooMany := Err.invalidArgument)
      (fun d ok => d.ran_routed (Program.routes ticketRow) ok)
  have ledgers : Ledger.ExactlyThisManyAccounts :=
    Attempt.exactlyOf (inner := Handler.entry Percolator.Conditional.Cleanup.closeBook
      getClockSlot Err.invalidArgument) (tooMany := Err.invalidArgument)
      (fun d ok => d.ran_routed (Program.routes bookRow) ok)
  exact ⟨⟨receipts, ledgers, fun d => (ticketAllowed d).mp, fun d => (bookAllowed d).mp⟩,
    ⟨fun d => (ticketAllowed d).mpr, fun d => (bookAllowed d).mpr⟩, ticketEffect, bookEffect⟩

#print axioms promises

end Percolator.Conditional.Proofs.Cleanup
