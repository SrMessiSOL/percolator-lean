import Percolator.Conditional.Audit.BooksHistorySelected
import Percolator.Conditional.Proofs.BooksHistoryPrices

/-! # Build the book and pair witnesses required by conservation. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Flow
open Percolator.Conditional.Conservation Percolator.Conditional.ClearingProofs

private theorem crossed {s : Audit.Books.SealCall} {lot : UInt64} {bids asks : List TicketRow}
    {r : Batches.Sealed}
    (sealedOk : (Batches.sealPlan s.contents s.c.slot).eval = .ok r)
    (after : s.book.after = Audit.Books.sealedBook s.book.before r)
    (history : Complete s lot bids asks) :
    Crossing s.contents.depth r.tick r.volume r.burn r.price lot bids asks := by
  obtain ⟨ds, buys, sells, bidQueue, askQueue, rfl, rfl, bidTerms, askTerms⟩ := history
  rw [after] at bidTerms askTerms
  let d := Audit.Post.depth s.book.before
  have bRoom := room (bidQueue 0 (by decide)) true
  have aRoom := room (askQueue 0 (by decide)) false
  have demandRoom : demand d 0 < 2^64 := by
    change size d.bid0 d.bid1 d.bid2 d.bid3 d.bid4 d.bid5 d.bid6 d.bid7 < 2^64 at bRoom
    change size d.bid7 d.bid6 d.bid5 d.bid4 d.bid3 d.bid2 d.bid1 d.bid0 < 2^64
    unfold size at bRoom ⊢
    omega
  have supplyRoom : supply d 7 < 2^64 := aRoom
  have best := clear_exact d demandRoom supplyRoom
  have facts := BatchProofs.seal_ok sealedOk
  have tick : r.tick = (clear d).tick := facts.tick
  have volumeEq : r.volume.toNat = matched d r.tick.toNat := by
    rw [tick, facts.volume]
    exact best.volume
  have supplyEq : (clear d).supply.toNat = supply d r.tick.toNat := by
    rw [tick]
    exact best.offered
  have inside : r.tick < 8 := UInt64.lt_iff_toNat_lt.mpr (by
    rw [tick]
    exact Nat.lt_succ_of_le best.inside)
  obtain ⟨bidPriority, bTotal⟩ := bidOrder d inside bRoom
  obtain ⟨askPriority, aTotal⟩ := askOrder d inside aRoom
  have bm : ∀ t ∈ (order true).flatMap buys, Matches d r.tick r.volume r.burn r.price lot true t := bidTerms
  have am : ∀ t ∈ (order false).flatMap sells, Matches d r.tick r.volume r.burn r.price lot false t := askTerms
  obtain ⟨bidSide, bids⟩ := series (ticks := order true) bidQueue bm bidPriority
  obtain ⟨askSide, asks⟩ := series (ticks := order false) askQueue am askPriority
  refine ⟨bm, am, bidSide, askSide, ?_, ?_, facts.sellCap⟩
  · exact Nat.le_trans (Nat.le_of_eq volumeEq)
      (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (bids.trans bTotal).symm))
  · exact Nat.le_trans facts.supply (Nat.le_of_eq (supplyEq.trans (asks.trans aTotal).symm))

theorem pairs {won : Bool} {session : Pubkey} {totals : Batches.Totals} {rows : List TicketRow}
    (trace : Combined won session totals rows) : Pairs won totals rows := by
  induction trace with
  | nil => exact .nil
  | @next prior bids asks other s d earlier closed consumed link book lost ih =>
    obtain ⟨_, _, _, r, valid, after, _⟩ := Books.sealBookEffect s closed
    obtain ⟨_, _, _, result, next, applied, _⟩ := Books.combineBooksEffect d consumed
    have sealedOk : (Batches.sealPlan s.contents s.c.slot).eval = .ok r :=
      (Books.sealBookPlan _ s.c.slot r).mpr valid
    have pair : (Batches.combinePlan d.pair d.c.slot).eval = .ok result :=
      (Books.combineBooksPlan _ d.c.slot result).mpr next
    have observed : FromSeal (if won then d.pair.passBook else d.pair.failBook) r := by
      have same := link.contents
      change FromSeal (if won then Audit.Books.seen d.yes.before else Audit.Books.seen d.no.before) r
      rw [← apply_ite Audit.Books.seen, same, after]
      exact ⟨rfl, rfl, rfl, rfl⟩
    rw [applied]
    exact Pairs.step (v := d.pair) (s := s.contents) (sealSlot := s.c.slot)
      (pairSlot := d.c.slot) (out := result) (r := r) (prior := prior)
      (bids := bids) (asks := asks) (other := other) ih sealedOk observed
      (crossed (s := s) sealedOk after book) lost pair

theorem selection : Selection := by
  intro won session v slot deadline rows closed
  unfold Selected
  cases closed with
  | void expired => rw [ite_eq_left expired]
  | live valid trace =>
    rw [valid]
    exact pairs trace

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
