import Percolator.Conditional.Audit.CustodyHistory
import Percolator.Conditional.Proofs.Custody
import Percolator.Conditional.Proofs.Post
import Percolator.Conditional.Proofs.Cleanup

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
    (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : Here m coin out d) (ok : d.ok) :
    (∀ side, gap m c side = gap m d.after side) ∧ slack m d.after = slack m c := by
  obtain ⟨_, bound, frame, _, _, paid⟩ := (effect coin out).2 d ok
  have liability : committed m d.after + (if coin then 0 else (balance coin (trader d).before).toNat) =
      committed m c + (if coin then 0 else (balance coin (trader d).after).toNat) := by
    unfold committed
    rw [← here.reward, ← same]
    cases coin <;> exact paid.liability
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
    rw [← here.escrow, d.after_acct ok (k := d.key vault) (.inl (by rw [rent]; exact bound.funded))]
  have moved := paid.backing
  rw [← before, ← after] at moved
  have unchanged (side : Bool) (ne : side ≠ coin) : held m d.after side = held m c side := by
    have different : m.token side ≠ m.token coin := by
      cases side <;> cases coin
      · exact absurd rfl ne
      · exact m.apart
      · exact m.apart.symm
      · exact absurd rfl ne
    have away : m.token side ∉ [d.key position, d.key wallet, d.key vault, d.key config] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.escrow, here.reward]
      exact ⟨fun h => m.external side (h ▸ here.member), (here.walletSeparate side).symm, different, m.distinct side⟩
    unfold held
    rw [d.after_of_onlyChanges ok frame away, same]
  constructor
  · intro side
    have changeOne := one m c d.after (d.key position) here.member (fun k mem ne => by
      have away : k ∉ [d.key position, d.key wallet, d.key vault, d.key config] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.escrow, here.reward]
        exact ⟨ne, fun e => here.walletOutside (e ▸ mem), fun e => m.external coin (e ▸ mem),
          fun e => m.market.separate (e ▸ mem)⟩
      rw [d.after_of_onlyChanges ok frame away, same]) side
    rw [← same] at changeOne
    change users m c side + (balance side (trader d).after).toNat =
      users m d.after side + (balance side (trader d).before).toNat at changeOne
    by_cases matchSide : side = coin
    · subst side
      cases coin <;> simp only [gap, Bool.false_eq_true, ↓reduceIte] at liability ⊢ <;> omega
    · have other : balance side (trader d).after = balance side (trader d).before := by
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
      have positions := Nat.add_right_cancel changeOne
      have tokens := unchanged side matchSide
      cases side <;> cases coin
      · exact absurd rfl matchSide
      · simp only [gap, Bool.false_eq_true, ↓reduceIte] at liability ⊢
        omega
      · simp only [gap, ↓reduceIte, positions, tokens]
      · exact absurd rfl matchSide
  · unfold slack
    cases coin
    · simp only [Bool.false_eq_true, ↓reduceIte] at liability
      omega
    · have sameCash := unchanged false (by decide)
      simp only [↓reduceIte] at liability
      omega

private theorem posted {m : Pool} {c : Chain} (d : Audit.Post.Call)
    (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : ForMarket m.market d)
    (outside : ∀ side, d.ticket.key ≠ m.token side) (ok : d.ok) :
    (∀ side, gap m c side = gap m d.after side + ticketFlow side d) ∧
    slack m d.after = slack m c + released d := by
  obtain ⟨_, frame, _, _, _, _, r, accounting, _, _, configUpdate⟩ := Post.effect d ok
  have unchanged (side : Bool) : held m d.after side = held m c side := by
    have away : m.token side ∉ [d.position.key, d.ticket.key, d.config.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.config]
      exact ⟨fun h => m.external side (h ▸ here.trader), (outside side).symm, m.distinct side⟩
    unfold held
    rw [d.after_of_onlyChanges ok frame away, same]
  have old : committed m c = d.config.before.pendingClaims.toNat := by
    unfold committed
    rw [← here.config, ← same]
    rfl
  have new : committed m d.after = d.config.after.pendingClaims.toNat := by
    unfold committed
    rw [← here.config]
    rfl
  constructor
  · intro side
    have changeOne := one m c d.after d.position.key here.trader (fun k mem ne => by
      have other : k ∉ [d.position.key, d.ticket.key, d.config.key] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.config]
        exact ⟨ne, fun e => here.other (e ▸ mem), fun e => m.market.separate (e ▸ mem)⟩
      rw [d.after_of_onlyChanges ok frame other, same]) side
    rw [← same] at changeOne
    change users m c side + (balance side d.position.after).toNat =
      users m d.after side + (balance side d.position.before).toNat at changeOne
    unfold gap ticketFlow
    rw [old, new, unchanged]
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · have fee : d.config.after.pendingClaims.toNat + r.fee.toNat = d.config.before.pendingClaims.toNat := by
      rw [configUpdate]
      exact accounting.2.1
    unfold slack released
    rw [old, new, unchanged]
    omega

private theorem notEmpty {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok)
    {k : Pubkey} (size : (d.after.acctOrEmpty k).data.size = Ticket.size.toNat) :
    d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  have either : d.after.accts k = none ∨ d.after.accts k = d.committed.accts k := by
    rw [d.after_eq ok]
    cases get : d.committed.accts k with
    | none => exact .inl (by simp only [removeEmptied, get])
    | some a =>
      simp only [removeEmptied, get]
      split
      · exact .inl rfl
      · exact .inr rfl
  rcases either with gone | same
  · unfold Chain.acctOrEmpty at size
    rw [gone] at size
    exact ((by decide : (0 : Nat) ≠ Ticket.size.toNat) size).elim
  · unfold Chain.acctOrEmpty
    rw [same]

/-- A rent refund changes only the balance in lamports at the receiving
    address. A closed record has no data. A book whose lots decreased
    still has the size of a book. Neither can be a future receipt. -/
private theorem cleanFrame {m : Pool} {c last : Chain} (step : Cleaning m c last)
    (k : Pubkey) (kept : Tracked m k ∨ (last.acctOrEmpty k).data.size = Ticket.size.toNat) :
    (last.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  cases step with
  | ticket d same _ _ notReceipt notBook ok =>
    obtain ⟨_, closed, _, payer, frame, book, _⟩ := Cleanup.ticketEffect d ok
    have bookRecord := (Cleanup.promises.1.2.2.1 d ok).2.2.1.2.1.2
    have neTicket : k ≠ d.ticket.key := by
      intro eq
      subst k
      rcases kept with tracked | size
      · exact notReceipt tracked
      rw [notEmpty d ok size] at size
      have empty : (d.committed.acctOrEmpty d.ticket.key).data.size = 0 := closed.2.1
      rw [empty] at size
      exact (by decide : (0 : Nat) ≠ Ticket.size.toNat) size
    have neBook : k ≠ d.book.key := by
      intro eq
      subst k
      rcases kept with tracked | size
      · exact notBook tracked
      have bytes : (d.after.acctOrEmpty d.book.key).data.size = Book.size.toNat :=
        book.2.2.trans bookRecord.2.2.1
      rw [bytes] at size
      exact (by decide : Book.size.toNat ≠ Ticket.size.toNat) size
    rw [← same]
    by_cases isPayer : k = d.payer.key
    · subst k
      have data := congrArg ChainAcct.data payer
      exact data
    have outside : k ∉ [d.ticket.key, d.book.key, d.payer.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨neTicket, neBook, isPayer⟩
    rw [d.after_of_onlyChanges ok frame outside]
  | book d same _ _ notBook ok =>
    obtain ⟨_, closed, _, payer, frame⟩ := Cleanup.bookEffect d ok
    have neBook : k ≠ d.book.key := by
      intro eq
      subst k
      rcases kept with tracked | size
      · exact notBook tracked
      rw [notEmpty d ok size] at size
      have empty : (d.committed.acctOrEmpty d.book.key).data.size = 0 := closed.2.1
      rw [empty] at size
      exact (by decide : (0 : Nat) ≠ Ticket.size.toNat) size
    rw [← same]
    by_cases isPayer : k = d.payer.key
    · subst k
      have data := congrArg ChainAcct.data payer
      exact data
    have outside : k ∉ [d.book.key, d.payer.key] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨neBook, isPayer⟩
    rw [d.after_of_onlyChanges ok frame outside]

private theorem cleanGap {m : Pool} {c last : Chain} (step : Cleaning m c last) :
    (∀ side, gap m c side = gap m last side) ∧ slack m last = slack m c := by
  have account (side : Bool) : users m last side = users m c side := by
    unfold users
    refine congrArg List.sum (List.map_congr_left fun k mem => ?_)
    rw [cleanFrame step k (.inl (.inl mem))]
  have budget : committed m last = committed m c := by
    unfold committed
    rw [cleanFrame step _ (.inl (.inr (.inl rfl)))]
  have amount (side : Bool) : held m last side = held m c side := by
    unfold held ChainAcct.splAmount
    rw [cleanFrame step _ (.inl (.inr (.inr ⟨side, rfl⟩)))]
  constructor
  · intro side
    unfold gap
    rw [account, budget, amount]
  · unfold slack
    rw [amount, budget]

theorem conserved : Conserved := by
  intro m c last ds trace side
  induction trace with
  | nil => simp
  | clean step _ ih => exact ((cleanGap step).1 side).trans ih
  | transfer _ _ d same here ok _ ih => exact ((preserves d same here ok).1 side).trans ih
  | post d same here outside ok _ ih =>
    rw [(posted d same here outside ok).1 side, ih, List.map_cons, List.sum_cons]
    omega

theorem slackEq : Slack := by
  intro m c last ds trace
  induction trace with
  | nil => simp
  | clean step _ ih => rw [ih, (cleanGap step).2]
  | transfer _ _ d same here ok _ ih => rw [ih, (preserves d same here ok).2]
  | post d same here outside ok _ ih =>
    rw [ih, (posted d same here outside ok).2, List.map_cons, List.sum_cons]
    omega

#print axioms conserved
#print axioms slackEq

/-- A record still needed for a future posting must survive. Its size is
    different from both SPL accounts, even if a wallet address is reused. -/
private theorem fresh {m : Pool} {c last : Chain} {ds : List Audit.Post.Call}
    (trace : Trace m c ds last) :
    (tickets ds).Nodup ∧ ∀ k ∈ tickets ds, ticketUnused c k ∧
      (c.acctOrEmpty k).data.size = Ticket.size.toNat ∧
      k ∉ m.market.positions ∧ k ≠ m.market.reward := by
  induction trace with
  | nil => simp [tickets]
  | clean step _ ih =>
    refine ⟨ih.1, ?_⟩
    intro k mem
    obtain ⟨zero, size, apart, other⟩ := ih.2 k mem
    have kept := cleanFrame step k (.inr size)
    unfold ticketUnused at zero ⊢
    rw [kept] at zero size
    exact ⟨zero, size, apart, other⟩
  | @transfer c last ds coin out d same here ok _ ih =>
    obtain ⟨_, _, changes, _, _, paid⟩ := (effect coin out).2 d ok
    refine ⟨ih.1, ?_⟩
    intro k mem
    obtain ⟨zero, record, apart, other⟩ := ih.2 k mem
    have size : (d.committed.acctOrEmpty k).data.size = Ticket.size.toNat := by
      rw [← notEmpty d ok record]
      exact record
    have tokenSize (i : Fin count) (h : (d.committed.acctOrEmpty (d.key i)).data.size = 165) :
        k ≠ d.key i := by
      intro eq
      rw [eq, h] at size
      exact (by decide : (165 : Nat) ≠ Ticket.size.toNat) size
    have src := tokenSize (source out) (paid.moved.sourceBytes.2.1.trans paid.moved.source.2.1)
    have dst := tokenSize (destination out) (paid.moved.destinationBytes.2.1.trans paid.moved.destination.2.1)
    have outside : k ∉ [d.key position, d.key wallet, d.key vault, d.key config] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, here.reward]
      refine ⟨fun h => apart (h.symm ▸ here.member), ?_⟩
      cases out
      · exact ⟨src, dst, other⟩
      · exact ⟨dst, src, other⟩
    unfold ticketUnused at zero ⊢
    rw [d.after_of_onlyChanges ok changes outside, same] at zero record
    exact ⟨zero, record, apart, other⟩
  | @post c last ds d same here _ ok _ ih =>
    obtain ⟨_, _, _, records, ready, _⟩ := (Post.succeeds d).mp ok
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
      refine ⟨?_, ?_, here.other, here.separate⟩
      · unfold ticketUnused
        rw [← same]
        exact before
      · rw [← same]
        exact records.2.2.1.2.2.2.1
    · obtain ⟨zero, record, apart, other⟩ := ih.2 _ member
      have different : k ≠ d.ticket.key := fun h => cannot (h ▸ member)
      have outside : k ∉ [d.position.key, d.ticket.key, d.config.key] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, here.config]
        exact fun h => h.elim (fun e => apart (e.symm ▸ here.trader)) (fun h => h.elim different other)
      unfold ticketUnused at zero ⊢
      rw [d.after_of_onlyChanges ok changes outside, same] at zero record
      exact ⟨zero, record, apart, other⟩

theorem noReplay : NoReplay := by
  intro m c last ds trace
  have h := fresh trace
  exact ⟨h.1, fun k mem => (h.2 k mem).1⟩

#print axioms noReplay

end Percolator.Conditional.Proofs.CustodyHistory
