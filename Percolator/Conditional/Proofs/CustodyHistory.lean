import Percolator.Conditional.Audit.CustodyHistory
import Percolator.Conditional.Proofs.Custody
import Percolator.Conditional.Proofs.Post

/-! Aggregate only the accounts in this decision. Account frames come
    from the accepted calls, including the SPL changes of the vaults. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Custody.Move Percolator.Conditional.Audit.Custody
open Percolator.Conditional.Audit.History Percolator.Conditional.Audit.CustodyHistory

private theorem one (m : Pool) (a b : Chain) (p : Pubkey) (member : p ∈ m.market.positions)
    (kept : ∀ k ∈ m.market.positions, k ≠ p → b.acctOrEmpty k = a.acctOrEmpty k) (side : Bool) :
    users m a side + (balance side (Position.readBytes (b.acctOrEmpty p).data)).toNat =
      users m b side + (balance side (Position.readBytes (a.acctOrEmpty p).data)).toNat := by
  let f (s : Chain) (k : Pubkey) := (balance side (Position.readBytes (s.acctOrEmpty k).data)).toNat
  have splitSum (s : Chain) : users m s side =
      f s p + ((m.market.positions.erase p).map (f s)).sum := by
    change (m.market.positions.map (f s)).sum = _
    rw [((List.perm_cons_erase member).map (f s)).sum_nat]
    rfl
  have rest : (m.market.positions.erase p).map (f b) = (m.market.positions.erase p).map (f a) := by
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨ne, mem⟩ := (List.Nodup.mem_erase_iff m.market.once).mp hk
    unfold f
    rw [kept k mem ne]
  change users m a side + f b p = users m b side + f a p
  rw [splitSum a, splitSum b, rest]
  omega

private theorem effect (coin out : Bool) : Effect (opcode coin out) coin out := by
  cases coin <;> cases out
  · exact Custody.deposits.1
  · exact Custody.withdrawals.1
  · exact Custody.deposits.2
  · exact Custody.withdrawals.2

private theorem preserves {m : Pool} {c : Chain} {coin out : Bool} (d : Call (opcode coin out))
    (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : Here m coin out d) (ok : d.ok)
    (side : Bool) : gap m c side = gap m d.after side := by
  obtain ⟨diff, bound, frame, _, amount, paid⟩ := (effect coin out).2 d ok
  have countOk : d.metas.length = count := by
    let loose : Attempt dispatch (opcode coin out) 0 := { d with enough := Nat.zero_le _ }
    exact (effect coin out).1 loose ok
  have noWallet : m.market.reward ≠ d.key wallet := by
    rw [← here.reward]
    exact d.apart_of_distinct countOk diff (by decide)
  have notPosition : m.market.reward ≠ d.key position := fun h => m.market.separate (h ▸ here.member)
  have outside : m.market.reward ∉ [d.key position, d.key wallet, d.key vault] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.escrow]
    exact ⟨notPosition, noWallet, (m.distinct coin).symm⟩
  have budget : free m d.after = free m c := by
    unfold free
    rw [d.after_of_onlyChanges ok frame outside, same]
  have changeOne := one m c d.after (d.key position) here.member (fun k mem ne => by
    have away : k ∉ [d.key position, d.key wallet, d.key vault] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.escrow]
      exact ⟨ne, fun e => here.walletOutside (e ▸ mem), fun e => m.external coin (e ▸ mem)⟩
    rw [d.after_of_onlyChanges ok frame away, same]) side
  rw [← same] at changeOne
  change users m c side + (balance side (trader d).after).toNat =
    users m d.after side + (balance side (trader d).before).toNat at changeOne
  unfold gap
  rw [budget]
  by_cases matchSide : side = coin
  · subst side
    have rent : (d.committed.acctOrEmpty (d.key vault)).lamports =
        (d.c.acctOrEmpty (d.key vault)).lamports := by
      cases out
      · exact paid.moved.destinationBytes.2.2.1 here.ordinary
      · exact paid.moved.sourceBytes.2.2.1 here.ordinary
    have before : held m c coin = Units d d.c vault := by
      unfold held Units
      rw [same, here.escrow]
    have after : held m d.after coin = Units d d.committed vault := by
      unfold held Units
      rw [← here.escrow, d.after_acct ok (.inl (by rw [rent]; exact bound.funded))]
    rw [before, after]
    have backing := paid.backing
    omega
  · have different : m.token side ≠ m.token coin := by
      cases side <;> cases coin
      · exact absurd rfl matchSide
      · exact m.apart
      · exact m.apart.symm
      · exact absurd rfl matchSide
    have away : m.token side ∉ [d.key position, d.key wallet, d.key vault] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.escrow]
      exact ⟨fun h => m.external side (h ▸ here.member), (here.walletSeparate side).symm, different⟩
    have unchanged : held m d.after side = held m c side := by
      unfold held
      rw [d.after_of_onlyChanges ok frame away, same]
    have other : balance side (trader d).after = balance side (trader d).before := by
      have keeps (n : UInt64) : balance side (update coin (trader d).before n) = balance side (trader d).before := by
        cases side <;> cases coin
        · exact absurd rfl matchSide
        · rfl
        · rfl
        · exact absurd rfl matchSide
      have rules := paid.rule
      split at rules
      · rw [rules.2.2.2, keeps]
      · rw [rules.2.2.2.2, keeps]
    rw [other] at changeOne
    rw [unchanged, Nat.add_right_cancel changeOne]

private theorem posted {m : Pool} {c : Chain} (d : Audit.Post.Call)
    (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : ForMarket m.market d)
    (outside : ∀ side, d.ticket.key ≠ m.token side) (ok : d.ok) (side : Bool) :
    gap m c side = gap m d.after side + ticketFlow side d := by
  obtain ⟨_, frame, _⟩ := Post.effect d ok
  have away : m.token side ∉ [d.position.key, d.ticket.key, d.config.key] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.config]
    exact ⟨fun h => m.external side (h ▸ here.trader), (outside side).symm, m.distinct side⟩
  have unchanged : held m d.after side = held m c side := by
    unfold held
    rw [d.after_of_onlyChanges ok frame away, same]
  have changeOne := one m c d.after d.position.key here.trader (fun k mem ne => by
    have other : k ∉ [d.position.key, d.ticket.key, d.config.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.config]
      exact ⟨ne, fun e => here.other (e ▸ mem), fun e => m.market.separate (e ▸ mem)⟩
    rw [d.after_of_onlyChanges ok frame other, same]) side
  rw [← same] at changeOne
  change users m c side + (balance side d.position.after).toNat =
    users m d.after side + (balance side d.position.before).toNat at changeOne
  have old : free m c = d.config.before.rollover.toNat := by
    unfold free
    rw [← here.config, ← same]
    rfl
  have new : free m d.after = d.config.after.rollover.toNat := by
    unfold free
    rw [← here.config]
    rfl
  unfold gap ticketFlow
  rw [old, new, unchanged]
  split <;> omega

theorem conserved : Conserved := by
  intro m c last ds trace side
  induction trace with
  | nil => simp
  | transfer _ _ d same here ok _ ih => exact (preserves d same here ok side).trans ih
  | post d same here outside ok _ ih =>
    rw [posted d same here outside ok side, ih, List.map_cons, List.sum_cons]
    omega

#print axioms conserved

end Percolator.Conditional.Proofs.CustodyHistory
