import Percolator.Conditional.Proofs.BooksHistoryQueue

/-! # At every clearing tick, the price walk accounts for the real book. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.BooksHistory
open Percolator.Conditional.ClearingProofs

private theorem extend (x y : UInt64) {n : Nat} (old : x.toNat = n)
    (fits : n + y.toNat < 2 ^ 64) : (x + y).toNat = n + y.toNat := by
  rw [UInt64.toNat_add, old, Nat.mod_eq_of_lt fits]

private theorem exactSum (a b c d e f g h : UInt64)
    (fits : a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat < 2^64) :
    (a + b + c + d + e + f + g + h).toNat =
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat := by
  have ab := extend a b rfl (by omega)
  have abc := extend _ c ab (by omega)
  have abcd := extend _ d abc (by omega)
  have abcde := extend _ e abcd (by omega)
  have abcdef := extend _ f abcde (by omega)
  have abcdefg := extend _ g abcdef (by omega)
  exact extend _ h abcdefg fits

theorem bidOrder (d : Depth) {level : UInt64} (inside : level < 8)
    (room : depthSize d true < 2^64) :
    ordered d true level (order true) 0 ∧
    volume d true level (order true) = demand d level.toNat := by
  change d.bid0.toNat + d.bid1.toNat + d.bid2.toNat + d.bid3.toNat + d.bid4.toNat + d.bid5.toNat + d.bid6.toNat + d.bid7.toNat < 2^64 at room
  have v0 : demand d 0 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat + d.bid4.toNat + d.bid3.toNat + d.bid2.toNat + d.bid1.toNat + d.bid0.toNat := rfl
  have v1 : demand d 1 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat + d.bid4.toNat + d.bid3.toNat + d.bid2.toNat + d.bid1.toNat := rfl
  have v2 : demand d 2 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat + d.bid4.toNat + d.bid3.toNat + d.bid2.toNat := rfl
  have v3 : demand d 3 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat + d.bid4.toNat + d.bid3.toNat := rfl
  have v4 : demand d 4 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat + d.bid4.toNat := rfl
  have v5 : demand d 5 = d.bid7.toNat + d.bid6.toNat + d.bid5.toNat := rfl
  have v6 : demand d 6 = d.bid7.toNat + d.bid6.toNat := rfl
  have v7 : demand d 7 = d.bid7.toNat := rfl
  have b0 : bucket d true 0 = d.bid0 := rfl
  have a0 : (ahead d true 0).toNat = d.bid1.toNat + d.bid2.toNat + d.bid3.toNat + d.bid4.toNat + d.bid5.toNat + d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 d.bid1 d.bid2 d.bid3 d.bid4 d.bid5 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b1 : bucket d true 1 = d.bid1 := rfl
  have a1 : (ahead d true 1).toNat = d.bid2.toNat + d.bid3.toNat + d.bid4.toNat + d.bid5.toNat + d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 0 d.bid2 d.bid3 d.bid4 d.bid5 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b2 : bucket d true 2 = d.bid2 := rfl
  have a2 : (ahead d true 2).toNat = d.bid3.toNat + d.bid4.toNat + d.bid5.toNat + d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 0 0 d.bid3 d.bid4 d.bid5 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b3 : bucket d true 3 = d.bid3 := rfl
  have a3 : (ahead d true 3).toNat = d.bid4.toNat + d.bid5.toNat + d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 0 0 0 d.bid4 d.bid5 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b4 : bucket d true 4 = d.bid4 := rfl
  have a4 : (ahead d true 4).toNat = d.bid5.toNat + d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 0 0 0 0 d.bid5 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b5 : bucket d true 5 = d.bid5 := rfl
  have a5 : (ahead d true 5).toNat = d.bid6.toNat + d.bid7.toNat := by
    have h := exactSum 0 0 0 0 0 0 d.bid6 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b6 : bucket d true 6 = d.bid6 := rfl
  have a6 : (ahead d true 6).toNat = d.bid7.toNat := by
    have h := exactSum 0 0 0 0 0 0 0 d.bid7 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b7 : bucket d true 7 = d.bid7 := rfl
  have a7 : (ahead d true 7).toNat = 0 := by
    have h := exactSum 0 0 0 0 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  rcases eight inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) [order, ordered, volume, atTick, Orders.eligible,
      v0, v1, v2, v3, v4, v5, v6, v7,
      b0, b1, b2, b3, b4, b5, b6, b7, a0, a1, a2, a3, a4, a5, a6, a7] <;> first | omega | rfl

theorem askOrder (d : Depth) {level : UInt64} (inside : level < 8)
    (room : depthSize d false < 2^64) :
    ordered d false level (order false) 0 ∧
    volume d false level (order false) = supply d level.toNat := by
  change d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat + d.ask6.toNat + d.ask7.toNat < 2^64 at room
  have v0 : supply d 0 = d.ask0.toNat := rfl
  have v1 : supply d 1 = d.ask0.toNat + d.ask1.toNat := rfl
  have v2 : supply d 2 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat := rfl
  have v3 : supply d 3 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat := rfl
  have v4 : supply d 4 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat := rfl
  have v5 : supply d 5 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat := rfl
  have v6 : supply d 6 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat + d.ask6.toNat := rfl
  have v7 : supply d 7 = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat + d.ask6.toNat + d.ask7.toNat := rfl
  have b0 : bucket d false 0 = d.ask0 := rfl
  have a0 : (ahead d false 0).toNat = 0 := by
    have h := exactSum 0 0 0 0 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b1 : bucket d false 1 = d.ask1 := rfl
  have a1 : (ahead d false 1).toNat = d.ask0.toNat := by
    have h := exactSum d.ask0 0 0 0 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b2 : bucket d false 2 = d.ask2 := rfl
  have a2 : (ahead d false 2).toNat = d.ask0.toNat + d.ask1.toNat := by
    have h := exactSum d.ask0 d.ask1 0 0 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b3 : bucket d false 3 = d.ask3 := rfl
  have a3 : (ahead d false 3).toNat = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat := by
    have h := exactSum d.ask0 d.ask1 d.ask2 0 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b4 : bucket d false 4 = d.ask4 := rfl
  have a4 : (ahead d false 4).toNat = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat := by
    have h := exactSum d.ask0 d.ask1 d.ask2 d.ask3 0 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b5 : bucket d false 5 = d.ask5 := rfl
  have a5 : (ahead d false 5).toNat = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat := by
    have h := exactSum d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 0 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b6 : bucket d false 6 = d.ask6 := rfl
  have a6 : (ahead d false 6).toNat = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat := by
    have h := exactSum d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 d.ask5 0 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  have b7 : bucket d false 7 = d.ask7 := rfl
  have a7 : (ahead d false 7).toNat = d.ask0.toNat + d.ask1.toNat + d.ask2.toNat + d.ask3.toNat + d.ask4.toNat + d.ask5.toNat + d.ask6.toNat := by
    have h := exactSum d.ask0 d.ask1 d.ask2 d.ask3 d.ask4 d.ask5 d.ask6 0 (by simp only [UInt64.reduceToNat] <;> omega)
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.add_zero] at h
    exact h
  rcases eight inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) [order, ordered, volume, atTick, Orders.eligible,
      v0, v1, v2, v3, v4, v5, v6, v7,
      b0, b1, b2, b3, b4, b5, b6, b7, a0, a1, a2, a3, a4, a5, a6, a7] <;> first | omega | rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
