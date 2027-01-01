import Percolator.Conditional.PostingProofs

/-!
# Signed flows of actual conditional ticket postings

Each row is a successful computation of Orders.settle. A crossing
supplies its two lists in the priority order of the sealed book.
Changes to user quote and to free Reward quote are counted together.
The fees cancel there, including fees on losing and unfilled tickets.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Flow
open Percolator.Conditional.Proofs (posting spent quantity)

structure TicketRow where
  v : Orders.Sealed
  r : Orders.Posted
  slot : UInt64
  ok : (Orders.settle v slot).eval = .ok r

def TicketRow.order (t : TicketRow) : Fills.Order := ⟨t.v.tick, t.v.lots, t.v.prior⟩

def TicketRow.q (t : TicketRow) : Int :=
  if t.v.buy = 1 then -(spent t.v t.r : Int) else (spent t.v t.r : Int)

def TicketRow.c (t : TicketRow) : Int :=
  if t.v.buy = 1 then (quantity t.v t.r : Int) else -(quantity t.v t.r : Int)

/-- A ticket frees its fee for Reward in the same computation. -/
theorem posted (t : TicketRow) :
    (t.r.cash.toNat : Int) - t.v.cash.toNat +
      ((t.v.committed.toNat : Int) - t.r.committed.toNat) = t.q ∧
    (t.r.stock.toNat : Int) - t.v.stock.toNat = t.c := by
  have p := posting t.ok
  have fees := p.liability
  by_cases side : t.v.buy = 1
  · obtain ⟨cash, stock⟩ := p.buy side
    simp only [TicketRow.q, TicketRow.c, side, ↓reduceIte]
    omega
  · obtain ⟨cash, stock⟩ := p.sell side
    simp only [TicketRow.q, TicketRow.c, side, ↓reduceIte]
    omega

/-- All rows on a winning side refer to the same clearing terms. -/
structure Matches (d : Depth) (level peer burn price lot : UInt64)
    (buy : Bool) (t : TicketRow) : Prop where
  depth : t.v.depth = d
  tick : t.v.level = level
  volume : t.v.volume = peer
  residual : t.v.burn = burn
  quote : t.v.price = price
  size : t.v.lot = lot
  side : t.v.buy = if buy then 1 else 0
  won : t.v.outcome = t.v.world + 1

/-- Coverage and FIFO order are explicit hypotheses. The sums below only
    count user postings. The unmatched difference is the protocol trade. -/
structure Crossing (d : Depth) (level peer burn price lot : UInt64)
    (bids asks : List TicketRow) : Prop where
  buyers : ∀ t ∈ bids, Matches d level peer burn price lot true t
  sellers : ∀ t ∈ asks, Matches d level peer burn price lot false t
  bidSide : Fills.BookSide d true level 0 (bids.map TicketRow.order)
  askSide : Fills.BookSide d false level 0 (asks.map TicketRow.order)
  demand : peer.toNat ≤ Fills.available true level (bids.map TicketRow.order)
  supply : peer.toNat + burn.toNat ≤ Fills.available false level (asks.map TicketRow.order)
  checked : (peer + burn).toNat = peer.toNat + burn.toNat

private def cap (peer burn : UInt64) : Bool → UInt64
  | true => peer
  | false => peer + burn

private def quoteFlow (n : Nat) : Bool → Int
  | true => -(n : Int)
  | false => (n : Int)

private def coinFlow (n : Nat) : Bool → Int
  | true => (n : Int)
  | false => -(n : Int)

variable {d : Depth} {level peer burn price lot : UInt64} {buy : Bool}

private theorem one {t : TicketRow} (m : Matches d level peer burn price lot buy t) :
    t.q = quoteFlow (Fills.fill d buy level true (cap peer burn buy) t.order * price.toNat) buy ∧
    t.c = coinFlow (Fills.fill d buy level true (cap peer burn buy) t.order * lot.toNat) buy := by
  have actual : t.r.fill.toNat = Fills.fill d buy level true (cap peer burn buy) t.order := by
    have e := (posting t.ok).fill_eq
    rw [m.depth, m.tick, m.volume, m.residual, m.won, m.side] at e
    cases buy <;> simpa [cap, TicketRow.order, Depth.pick] using e
  rw [TicketRow.q, TicketRow.c, spent, quantity, actual, m.quote, m.size, m.side]
  cases buy <;> simp [quoteFlow, coinFlow]

private theorem side_totals {rows : List TicketRow}
    (allRows : ∀ t ∈ rows, Matches d level peer burn price lot buy t) :
    let f := Fills.fill d buy level true (cap peer burn buy)
    (rows.map TicketRow.q).sum = quoteFlow (Fills.amount f price (rows.map TicketRow.order)) buy ∧
    (rows.map TicketRow.c).sum = coinFlow (Fills.amount f lot (rows.map TicketRow.order)) buy := by
  induction rows with
  | nil => cases buy <;> simp [Fills.amount, Fills.total, quoteFlow, coinFlow]
  | cons t rest ih =>
    obtain ⟨firstQ, firstC⟩ := one (allRows t List.mem_cons_self)
    obtain ⟨restQ, restC⟩ := ih fun x hx => allRows x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, firstQ, firstC, restQ, restC]
    have neg (a b : Int) : -(a + b) = -a + -b := by omega
    cases buy <;> simp only [Fills.amount, Fills.total, quoteFlow, coinFlow,
      Int.natCast_add, neg, and_self] <;> first | rfl | exact ⟨rfl, rfl⟩

theorem cross {bids asks : List TicketRow} (h : Crossing d level peer burn price lot bids asks) :
    ((bids ++ asks).map TicketRow.q).sum = (↑(burn.toNat * price.toNat) : Int) ∧
    ((bids ++ asks).map TicketRow.c).sum = -(↑(burn.toNat * lot.toNat) : Int) := by
  obtain ⟨bidQ, bidC⟩ := side_totals h.buyers
  obtain ⟨askQ, askC⟩ := side_totals h.sellers
  obtain ⟨_, _, quote, coin⟩ :=
    Fills.winner_totals h.bidSide h.askSide h.demand h.supply h.checked price lot
  simp only [List.map_append, List.sum_append, bidQ, askQ, bidC, askC, quoteFlow, coinFlow, cap]
  rw [quote, coin]
  omega

/-- A losing ticket transfers no principal. Its fee still enters Reward
    by posted, regardless of the order in which tickets are processed. -/
theorem lose (rows : List TicketRow) (lost : ∀ t ∈ rows, t.v.outcome ≠ t.v.world + 1) :
    (rows.map TicketRow.q).sum = 0 ∧ (rows.map TicketRow.c).sum = 0 := by
  induction rows with
  | nil => simp
  | cons t rest ih =>
    have off := lost t List.mem_cons_self
    have zero := (posting t.ok).fill
    simp [Proofs.executableLots, Depth.pick, off] at zero
    obtain ⟨restQ, restC⟩ := ih fun x hx => lost x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, restQ, restC]
    simp [TicketRow.q, TicketRow.c, spent, quantity, zero]

#print axioms posted
#print axioms cross
#print axioms lose

end Percolator.Conditional.Flow
