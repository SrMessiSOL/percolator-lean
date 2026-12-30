import Percolator.Conditional.Impl.Orders
import Percolator.Reward.Proofs.ScalarFacts

/-!
# Aggregate execution of conditional tickets

The list is a proof witness in price/FIFO order, independent of the
order in which users post tickets. BookSide is the receipt invariant
required of that list. The cap hypotheses are supplied by clearing.
No bound on the number of tickets is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Fills

structure Order where
  tick : UInt64
  lots : UInt64
  prior : UInt64

def accepted (buy : Bool) (level : UInt64) (o : Order) : UInt64 :=
  Depth.pick (Orders.eligible buy o.tick level) o.lots 0

/-- The checked addition in Orders.settle must fit on every eligible
    ticket. Strictly better prices come from final depth, then the stored
    FIFO prefix counts earlier tickets at this price. Ineligible tickets
    need no priority assumption and advance the offset by zero. -/
def BookSide (d : Depth) (buy : Bool) (level : UInt64) : Nat → List Order → Prop
  | _, [] => True
  | offset, o :: rest =>
    (Orders.eligible buy o.tick level = true →
      (ahead d buy o.tick).toNat + o.prior.toNat = offset ∧ offset < 2^64) ∧
    BookSide d buy level (offset + (accepted buy level o).toNat) rest

def fill (d : Depth) (buy : Bool) (level : UInt64) (won : Bool) (cap : UInt64)
    (o : Order) : Nat :=
  min (Depth.pick won (accepted buy level o) 0).toNat
    (Orders.remaining cap (ahead d buy o.tick + o.prior)).toNat

def total (f : Order → Nat) : List Order → Nat
  | [] => 0
  | o :: rest => f o + total f rest

def available (buy : Bool) (level : UInt64) :=
  total (fun o => (accepted buy level o).toNat)

theorem remaining_exact (cap prior : UInt64) :
    (Orders.remaining cap prior).toNat = cap.toNat - prior.toNat := by
  unfold Orders.remaining
  split
  · rename_i h
    exact UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)))
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.reduceToNat]
    omega

private theorem priority (d : Depth) (buy : Bool) (level cap : UInt64) (o : Order)
    (offset : Nat) (h : Orders.eligible buy o.tick level = true →
      (ahead d buy o.tick).toNat + o.prior.toNat = offset ∧ offset < 2^64) :
    fill d buy level true cap o = min (accepted buy level o).toNat (cap.toNat - offset) := by
  by_cases ok : Orders.eligible buy o.tick level = true
  · obtain ⟨eq, small⟩ := h ok
    rw [fill, remaining_exact, UInt64.toNat_add, eq, Nat.mod_eq_of_lt small]
    rfl
  · simp [fill, accepted, Depth.pick, ok]

variable {d : Depth} {buy : Bool} {level cap : UInt64} {orders : List Order} {offset : Nat}

/-- A partial fill at the boundary consumes exactly the residual cap.
    All later tickets receive zero. The equality also covers an empty
    side, a zero cap and a cap larger than the entire side. -/
theorem fills_exact (side : BookSide d buy level offset orders) (cap : UInt64) :
    total (fill d buy level true cap) orders =
      min (available buy level orders) (cap.toNat - offset) := by
  induction orders generalizing offset with
  | nil => simp [total, available]
  | cons o rest ih =>
    rw [BookSide] at side
    rw [total, priority d buy level cap o offset side.1, ih side.2]
    unfold available
    rw [total]
    omega

/-- Quantity times the price gives USDC atoms. Quantity times the lot
    size gives COIN atoms. Both products here are sums over individual
    tickets, before fees are credited to Reward. -/
def amount (f : Order → Nat) (unitSize : UInt64) (xs : List Order) :=
  total (fun o => f o * unitSize.toNat) xs

theorem amount_eq (f : Order → Nat) (unitSize : UInt64) (xs : List Order) :
    amount f unitSize xs = total f xs * unitSize.toNat := by
  unfold amount
  induction xs with
  | nil => simp [total]
  | cons o rest ih => rw [total, total, ih, Nat.add_mul]

theorem covers (side : BookSide d buy level 0 orders)
    (enough : cap.toNat ≤ available buy level orders) :
    total (fill d buy level true cap) orders = cap.toNat := by
  rw [fills_exact side, Nat.sub_zero, Nat.min_eq_right enough]

theorem winner_totals {bids asks : List Order} {peer burn sellCap : UInt64}
    (b : BookSide d true level 0 bids) (a : BookSide d false level 0 asks)
    (demand : peer.toNat ≤ available true level bids)
    (supply : peer.toNat + burn.toNat ≤ available false level asks)
    (checked : sellCap.toNat = peer.toNat + burn.toNat) (price lot : UInt64) :
    let buyers := fill d true level true peer
    let sellers := fill d false level true sellCap
    total buyers bids = peer.toNat ∧
    total sellers asks = peer.toNat + burn.toNat ∧
    amount sellers price asks = amount buyers price bids + burn.toNat * price.toNat ∧
    amount sellers lot asks = amount buyers lot bids + burn.toNat * lot.toNat := by
  have bought := covers b demand
  have sold := covers a (cap := sellCap) (by rw [checked]; exact supply)
  dsimp only
  rw [amount_eq, amount_eq, amount_eq, amount_eq, bought, sold, checked,
    Nat.add_mul, Nat.add_mul]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem loser_totals (d : Depth) (buy : Bool) (level cap price lot : UInt64)
    (orders : List Order) :
    let f := fill d buy level false cap
    total f orders = 0 ∧ amount f price orders = 0 ∧ amount f lot orders = 0 := by
  have noLots : total (fill d buy level false cap) orders = 0 := by
    induction orders with
    | nil => rfl
    | cons o rest ih =>
      rw [total, ih]
      simp [fill, Depth.pick]
  dsimp only
  rw [amount_eq, amount_eq, noLots, Nat.zero_mul, Nat.zero_mul]
  exact ⟨rfl, rfl, rfl⟩

end Percolator.Conditional.Fills
