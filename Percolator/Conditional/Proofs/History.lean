import Percolator.Conditional.Audit.History
import Percolator.Conditional.Proofs.Post
import Percolator.Conditional.Conservation

/-! # Each accepted posting consumes a new ticket and accounts for one position

Derive the aggregate transition from the actual balance records after each
instruction. Book completeness and the identity of the receipt set belong
to the earlier placement and clearing history.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Percolator.Conditional.Proofs.History
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Audit.History
open Percolator.Conditional.Conservation

private theorem fresh {m : Market} {c last : Chain} {ds : List Audit.Post.Call}
    (trace : Posted m c ds last) :
    (tickets ds).Nodup ∧ ∀ k ∈ tickets ds, ticketUnused c k ∧ k ∉ m.positions ∧ k ≠ m.reward := by
  induction trace with
  | nil => simp [tickets]
  | @step c last ds d same here ok _ ih =>
    obtain ⟨_, _, _, _, ready, _⟩ := (Post.succeeds d).mp ok
    obtain ⟨_, _, _, _, _, _, _, before, _, _⟩ := ready
    obtain ⟨_, changes, _, _, _, after, _⟩ := Post.effect d ok
    have marked : (Ticket.readBytes (d.after.acctOrEmpty d.ticket.key).data).done = 1 :=
      congrArg Ticket.done after
    have cannot : d.ticket.key ∉ tickets ds := by
      intro used
      have zero := (ih.2 _ used).1
      unfold ticketUnused at zero
      rw [marked] at zero
      contradiction
    refine ⟨List.nodup_cons.mpr ⟨cannot, ih.1⟩, ?_⟩
    intro k mem
    change k ∈ d.ticket.key :: tickets ds at mem
    rcases List.mem_cons.mp mem with eq | member
    · subst k
      refine ⟨?_, here.other, here.separate⟩
      unfold ticketUnused
      rw [← same]
      exact before
    · obtain ⟨zero, apart, other⟩ := ih.2 _ member
      have different : k ≠ d.ticket.key := fun h => cannot (h ▸ member)
      have outside : k ∉ [d.position.key, d.ticket.key, d.config.key] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, here.config]
        exact fun h => h.elim (fun e => apart (e.symm ▸ here.trader)) (fun h => h.elim different other)
      refine ⟨?_, apart, other⟩
      unfold ticketUnused at zero ⊢
      rw [d.after_of_onlyChanges ok changes outside, same] at zero
      exact zero

theorem once : Once := by
  intro m c last ds trace
  have h := fresh trace
  exact ⟨h.1, fun k mem => (h.2 k mem).1⟩

def funds (c : Chain) (field : Position → UInt64) (k : Pubkey) : Nat :=
  (field (Position.readBytes (c.acctOrEmpty k).data)).toNat

def ledger (m : Market) (c : Chain) : Ledger :=
  ⟨(m.positions.map (funds c Position.cash)).sum,
   (m.positions.map (funds c Position.stock)).sum,
   (Percolator.Reward.Rec.Reward.readBytes (c.acctOrEmpty m.reward).data).pendingClaims⟩

private theorem changeOne (m : Market) (c : Chain) (d : Audit.Post.Call)
    (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : ForMarket m d) (ok : d.ok)
    (field : Position → UInt64) :
    (m.positions.map (funds c field)).sum + (field d.position.after).toNat =
      (m.positions.map (funds d.after field)).sum + (field d.position.before).toNat := by
  have changes := (Post.effect d ok).2.1
  have splitSum (s : Chain) :
      (m.positions.map (funds s field)).sum = funds s field d.position.key +
        ((m.positions.erase d.position.key).map (funds s field)).sum := by
    rw [((List.perm_cons_erase here.trader).map (funds s field)).sum_nat]
    rfl
  have rest : (m.positions.erase d.position.key).map (funds d.after field) =
      (m.positions.erase d.position.key).map (funds c field) := by
    refine List.map_congr_left fun k inRest => ?_
    obtain ⟨ne, mem⟩ := (List.Nodup.mem_erase_iff m.once).mp inRest
    have outside : k ∉ [d.position.key, d.ticket.key, d.config.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, here.config]
      exact fun h => h.elim ne (fun h => h.elim (fun e => here.other (e ▸ mem))
        (fun e => m.separate (e ▸ mem)))
    unfold funds
    rw [d.after_of_onlyChanges ok changes outside, same]
  have old : funds c field d.position.key = (field d.position.before).toNat := by
    unfold funds
    rw [← same]
    rfl
  have new : funds d.after field d.position.key = (field d.position.after).toNat := rfl
  rw [splitSum c, splitSum d.after, rest, old, new]
  omega

/-- Match the observed inputs, never the effects, of the calls to the
    submitted accounting rows. Determinism identifies the actual output. -/
def Linked : List Audit.Post.Call → List Flow.TicketRow → Prop
  | [], [] => True
  | d :: ds, t :: ts => t.v = Audit.Post.observed d ∧ t.slot = d.c.slot ∧ Linked ds ts
  | _, _ => False

theorem posts {m : Market} {c last : Chain} {ds : List Audit.Post.Call}
    (trace : Posted m c ds last) {rows : List Flow.TicketRow} (link : Linked ds rows) :
    Posts (ledger m c) rows (ledger m last) := by
  induction trace generalizing rows with
  | nil =>
    cases rows with
    | nil => exact .nil _
    | cons => simp [Linked] at link
  | @step c last ds d same here ok _ ih =>
    cases rows with
    | nil => simp [Linked] at link
    | cons t ts =>
      simp only [Linked] at link
      obtain ⟨seen, clock, rest⟩ := link
      obtain ⟨_, _, _, _, _, _, r, _, computed, update, config⟩ := Post.effect d ok
      have plan := t.ok
      rw [seen, clock] at plan
      have result := Except.ok.inj (plan.symm.trans computed)
      refine Posts.cons (y := ledger m d.after) ?_ ?_ ?_ ?_ (ih rest)
      · have q := changeOne m c d same here ok Position.cash
        rw [update] at q
        rw [result, seen]
        exact q
      · have a := changeOne m c d same here ok Position.stock
        rw [update] at a
        rw [result, seen]
        exact a
      · rw [seen]
        change (Percolator.Reward.Rec.Reward.readBytes (d.c.acctOrEmpty d.config.key).data).pendingClaims =
          (Percolator.Reward.Rec.Reward.readBytes (c.acctOrEmpty m.reward).data).pendingClaims
        rw [same, here.config]
      · rw [result]
        change r.committed =
          (Percolator.Reward.Rec.Reward.readBytes (d.after.acctOrEmpty m.reward).data).pendingClaims
        rw [← here.config]
        exact (congrArg Percolator.Reward.Rec.Reward.pendingClaims config).symm

#print axioms once
#print axioms posts

end Percolator.Conditional.Proofs.History
