import Percolator.Conditional.FlowProofs
import Percolator.Conditional.ReserveProofs
import Percolator.Conditional.BatchProofs

/-!
# Conservation across a conditional decision

The witnesses are successful computations of the DSL plans. A book witness
connects its depth to the list of tickets in priority order. A posting trace
can use any permutation of that list, including interleaved books and users.
The frame for each step states only how the affected position is replaced
in the aggregate. Reward obligations are threaded separately.

This is a proof about a complete ledger transition. It does not assume an
equality between the initial and final balances. It needs complete books,
faithful account bindings and the absence of unrelated changes during the
trace. It is not a proof of Solana account decoding or of the token program.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Percolator.Conditional.Conservation
open Flow

def Covers (rows : List TicketRow) (cost atoms : Nat) : Prop :=
  (rows.map TicketRow.q).sum = (cost : Int) ∧
  (rows.map TicketRow.c).sum = -(atoms : Int)

theorem empty : Covers [] 0 0 := by simp [Covers]

theorem append {a b : List TicketRow} {q c u v : Nat}
    (ha : Covers a q c) (hb : Covers b u v) :
    Covers (a ++ b) (q + u) (c + v) := by
  unfold Covers
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      ha.1, hb.1, ha.2, hb.2]
  omega

theorem book {v : Batches.SealView} {slot lot : UInt64} {r : Batches.Sealed}
    {bids asks other : List TicketRow}
    (ok : (Batches.sealPlan v slot).eval = .ok r)
    (h : Crossing v.depth r.tick r.volume r.burn r.price lot bids asks)
    (lost : ∀ t ∈ other, t.v.outcome ≠ t.v.world + 1) :
    Covers ((bids ++ asks) ++ other) r.spent.toNat (r.burn.toNat * lot.toNat) := by
  rw [(BatchProofs.seal_ok ok).spent]
  have rest : Covers other 0 0 := by simpa [Covers] using lose other lost
  exact append (q := r.burn.toNat * r.price.toNat) (c := r.burn.toNat * lot.toNat) (cross h) rest

def cost (won : Bool) (s : Batches.Totals) : Nat :=
  if won then s.passSpent.toNat else s.failSpent.toNat

def atoms (won : Bool) (s : Batches.Totals) : Nat :=
  if won then s.passBurn.toNat else s.failBurn.toNat

/-- Extend the invariant by one actual pair. Only the selected world
    contributes principal. Losing orders are included in the book proof. -/
theorem combine {v : Batches.CombineView} {slot : UInt64} {r : Batches.Totals}
    {earlier more : List TicketRow} (won : Bool)
    (ok : (Batches.combinePlan v slot).eval = .ok r)
    (before : Covers earlier (cost won v.prev) (atoms won v.prev))
    (one : Covers more (if won then v.passBook.spent.toNat else v.failBook.spent.toNat)
      ((if won then v.passBook.burn.toNat else v.failBook.burn.toNat) * v.lot.toNat)) :
    Covers (earlier ++ more) (cost won r) (atoms won r) := by
  have a := BatchProofs.combine_ok ok
  cases won
  · simp only [cost, atoms, Bool.false_eq_true, ↓reduceIte, a.failSpent, a.failBurn]
    exact append before one
  · simp only [cost, atoms, ↓reduceIte, a.passSpent, a.passBurn]
    exact append before one

def last (v : Close.View) : Batches.Totals :=
  ⟨v.prices.yes, v.prices.no, v.yesCost, v.noCost, v.yesBurn, v.noBurn, v.gap, v.combined⟩

/-- A selected observation is read back from the same sealed book. -/
structure FromSeal (o : Batches.Observation) (r : Batches.Sealed) : Prop where
  price : o.price = r.price
  volume : o.volume = r.volume
  spent : o.spent = r.spent
  burn : o.burn = r.burn

/-- Build a witness from zero totals. Each step must actually seal the
    winning book, account for the opposite receipts and combine the pair.
    No equality about the final spend or burn is an input. -/
inductive Pairs (won : Bool) : Batches.Totals → List TicketRow → Prop where
  | nil : Pairs won ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0, 0, 0, 0⟩ []
  | step {v : Batches.CombineView} {out : Batches.Totals} {s : Batches.SealView}
      {r : Batches.Sealed} {sealSlot pairSlot : UInt64}
      {prior bids asks other : List TicketRow}
      (earlier : Pairs won v.prev prior)
      (sealedOk : (Batches.sealPlan s sealSlot).eval = .ok r)
      (link : FromSeal (if won then v.passBook else v.failBook) r)
      (crossed : Crossing s.depth r.tick r.volume r.burn r.price v.lot bids asks)
      (lost : ∀ t ∈ other, t.v.outcome ≠ t.v.world + 1)
      (paired : (Batches.combinePlan v pairSlot).eval = .ok out) :
      Pairs won out (prior ++ ((bids ++ asks) ++ other))

theorem Pairs.covers {won : Bool} {totals : Batches.Totals} {rows : List TicketRow}
    (pairs : Pairs won totals rows) : Covers rows (cost won totals) (atoms won totals) := by
  induction pairs with
  | nil => cases won <;> exact empty
  | step _ sealedOk link crossed lost paired ih =>
    apply combine won paired ih
    have batch := book sealedOk crossed lost
    have spent := link.spent
    have burn := link.burn
    cases won <;> simp only [Bool.false_eq_true, ↓reduceIte] at spent burn ⊢ <;>
      rw [spent, burn] <;> exact batch

/-- No postings on VOID. In particular the winner's book is not needed
    to prove refunds for a missing batch or late delivery. -/
def Selected (v : Close.View) (slot deadline : UInt64) (won : Bool)
    (rows : List TicketRow) : Prop :=
  if ReserveProofs.voided v slot deadline then rows = [] else
    Pairs won (last v) rows

theorem chosen {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    {rows : List TicketRow}
    (ok : (Close.settle v slot deadline won veto).eval = .ok r)
    (selected : Selected v slot deadline won rows) : Covers rows r.spend.toNat r.burn.toNat := by
  have a := ReserveProofs.accounted ok
  rw [a.spend, a.burn]
  unfold Selected at selected
  split at selected
  · rename_i void
    rw [void, selected]
    exact empty
  · rename_i live
    rw [Bool.eq_false_iff.mpr live]
    have h := selected.covers
    cases won <;> exact h

structure Ledger where
  cash : Nat
  stock : Nat
  committed : UInt64

inductive Posts : Ledger → List TicketRow → Ledger → Prop where
  | nil (x : Ledger) : Posts x [] x
  | cons {x y z : Ledger} {t : TicketRow} {rows : List TicketRow}
      (cash : x.cash + t.r.cash.toNat = y.cash + t.v.cash.toNat)
      (stock : x.stock + t.r.stock.toNat = y.stock + t.v.stock.toNat)
      (start : t.v.committed = x.committed) (finish : t.r.committed = y.committed)
      (tail : Posts y rows z) : Posts x (t :: rows) z

theorem net {x z : Ledger} {rows : List TicketRow} (steps : Posts x rows z) :
    (z.cash : Int) - z.committed.toNat - ((x.cash : Int) - x.committed.toNat) =
      (rows.map TicketRow.q).sum ∧
    (z.stock : Int) - x.stock = (rows.map TicketRow.c).sum := by
  induction steps with
  | nil => simp
  | @cons x y z t rows cash stock start finish _ ih =>
    have h := posted t
    rw [start, finish] at h
    simp only [List.map_cons, List.sum_cons]
    constructor <;> omega

theorem obligations {x z : Ledger} {rows : List TicketRow} (steps : Posts x rows z) :
    z.committed.toNat ≤ x.committed.toNat := by
  induction steps with
  | nil => exact Nat.le_refl _
  | @cons x y z t rows _ _ start finish _ ih =>
    have h := (Percolator.Conditional.Proofs.posting t.ok).liability
    rw [start, finish] at h
    omega

private theorem permSum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Quote is conserved including fees released and unreleased veto funds.
    The only net reduction in user COIN is the amount sent to burn. -/
theorem conserved {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    {rows actual : List TicketRow} {x z : Ledger}
    (ok : (Close.settle v slot deadline won veto).eval = .ok r)
    (selected : Selected v slot deadline won rows)
    (same : actual.Perm rows) (steps : Posts x actual z) (start : x.committed = r.committed) :
    z.cash + v.committed.toNat + r.held.toNat =
      x.cash + z.committed.toNat + v.budget.toNat + v.veto.toNat ∧
    z.stock + r.burn.toNat = x.stock := by
  have pool := (ReserveProofs.accounted ok).balanced
  have h := chosen ok selected
  obtain ⟨quote, coin⟩ := net steps
  rw [start, permSum (same.map TicketRow.q), h.1] at quote
  rw [permSum (same.map TicketRow.c), h.2] at coin
  constructor <;> omega

/-- Physical balances of both vaults during posting. Other liabilities
    (including ordinary Reward and other sessions) are framed out. The
    signed changes of the remaining tickets account for the gap between
    the two on-chain vaults and the positions already updated. The burn
    occurs at publication, before the first ticket can be posted. -/
theorem inFlight {v : Close.View} {slot deadline : UInt64} {won veto : Bool} {r : Close.Result}
    {rows done pending : List TicketRow} {x z : Ledger}
    {quoteVault beforeEscrow afterEscrow otherQuote otherCoin : Nat}
    (ok : (Close.settle v slot deadline won veto).eval = .ok r)
    (selected : Selected v slot deadline won rows)
    (same : (done ++ pending).Perm rows) (steps : Posts x done z) (start : x.committed = r.committed)
    (cashBacked : v.committed.toNat =
      x.cash + v.budget.toNat + v.veto.toNat + otherQuote ∧ v.committed.toNat ≤ quoteVault)
    (coinBacked : beforeEscrow = x.stock + otherCoin)
    (tokenBurn : afterEscrow + r.burn.toNat = beforeEscrow) :
    ((z.committed.toNat : Int) = (z.cash : Int) + r.held.toNat + otherQuote +
        (pending.map TicketRow.q).sum ∧ z.committed.toNat ≤ quoteVault) ∧
    (afterEscrow : Int) = (z.stock : Int) + otherCoin + (pending.map TicketRow.c).sum := by
  have pool := (ReserveProofs.accounted ok).balanced
  obtain ⟨q, c⟩ := chosen ok selected
  rw [← permSum (same.map TicketRow.q), List.map_append, List.sum_append] at q
  rw [← permSum (same.map TicketRow.c), List.map_append, List.sum_append] at c
  obtain ⟨quote, coin⟩ := net steps
  rw [start] at quote
  have lower := obligations steps
  rw [start] at lower
  have release := (ReserveProofs.accounted ok).released
  obtain ⟨initial, backed⟩ := cashBacked
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- The token transfer is a boundary assumption. The internal credit or
    debit is derived from the checked plan, for either token. -/
theorem deposited {v : Custody.Move.View} {slot : UInt64} {r : Custody.Move.Plan}
    {initial final : Nat} (ok : (Custody.Move.transferPlan false v slot).eval = .ok r)
    (sent : final + r.amount.toNat = initial) :
    final + r.balance.toNat = initial + v.balance.toNat := by
  rw [(Proofs.deposit ok).balance]
  omega

theorem withdrawn {v : Custody.Move.View} {slot : UInt64} {r : Custody.Move.Plan}
    {initial final : Nat} (ok : (Custody.Move.transferPlan true v slot).eval = .ok r)
    (received : initial + r.amount.toNat = final) :
    final + r.balance.toNat = initial + v.balance.toNat := by
  have h := Proofs.withdrawal ok
  rw [h.balance, ← received, h.amount]
  rfl

#print axioms book
#print axioms combine
#print axioms Pairs.covers
#print axioms conserved
#print axioms inFlight
#print axioms deposited
#print axioms withdrawn
end Percolator.Conditional.Conservation
