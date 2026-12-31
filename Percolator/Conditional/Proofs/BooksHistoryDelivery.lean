import Percolator.Conditional.Proofs.Backing
import Percolator.Conditional.Proofs.BooksHistorySelected
import Percolator.Conditional.Proofs.CustodyDelivery
import Percolator.Conditional.Proofs.GovernanceFinish
import Percolator.Conditional.Proofs.GovernanceVeto

/-!
# Publication through posting, including the actual Reward write

The amount committed by Reward after publication follows from
the committed configuration, even when burning calls the token program.
The placement, sealing and combination history supplies the selected rows.
Only the identified market and the scoped history of its accounts enter
the accounting. The initial backing and external liabilities stay explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
namespace Percolator.Conditional.Proofs.BooksHistory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open Percolator.Conditional.Audit.BooksHistory Percolator.Conditional.Conservation
open Percolator.Conditional.Audit.CustodyHistory Percolator.Conditional.Close.Finish
open Percolator.Reward.Rec (Reward)

private theorem claims (d : Audit.Finish.Call) (ok : d.ok) {v : Close.View} {r : Close.Result}
    (written : WroteBut d.c d.committed d.pid (Audit.Finish.changes d v r)
      (if r.burn != 0 then [d.key escrow, d.key mint] else [])) :
    (Reward.readBytes (d.committed.acctOrEmpty (d.key config)).data).pendingClaims = r.committed := by
  obtain ⟨_, n, distinct, _, specs, _⟩ := GovernanceFinish.onlyIf d ok
  have record : IsRecord (d.c.acctOrEmpty (d.key config)) d.pid Reward.size Reward.marker :=
    ((d.sat_record config (Reward.account {writable := true}) rfl rfl rfl rfl (by decide)).mp
      (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have aside : d.key config ∉ (if r.burn != 0 then [d.key escrow, d.key mint] else []) := by
    split
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun e => e.elim (d.apart_of_distinct n distinct (by decide))
        (d.apart_of_distinct n distinct (by decide))
    · exact List.not_mem_nil
  let ps : List Reward.Put := [.pendingClaims r.committed]
  have is : (d.committed.acctOrEmpty (d.key config)).data =
      DslLifecycle.applyWordsBytes (d.c.acctOrEmpty (d.key config)).data (Reward.set ps).words := by
    cases get : d.c.accts (d.key config) with
    | none => exact absurd (by simp [Chain.acctOrEmpty, get]) record.1
    | some a =>
      have now := written.written (d.key config, (Reward.set ps).words) (.tail _ (.head _)) aside a get
      change d.committed.accts (d.key config) = _ at now
      simp only [Chain.acctOrEmpty, get, now]
      exact TypedRecord.afterWrites_eq _ _
  rw [is, Reward.readBytes_set _ ps (Nat.le_of_eq record.2.2.1.symm)] <;> rfl

/-- With only postings interleaved, quote including claims and the hold
is conserved. The only loss of COIN is the burn at publication. -/
theorem postedBalances (d : Audit.Finish.Call) (ok : d.ok) :
    ∃ (v : Close.View) (r : Close.Result),
      (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
      Audit.Finish.Amounts d.c.slot v r ∧
      (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
        (d.c.acctOrEmpty (d.key mint)).splSupply.toNat ∧
      ∀ (m : Audit.History.Market) (finish : Chain) (ds : List Audit.Post.Call)
        (rows posted : List Flow.TicketRow),
        m.session = d.key decision → m.reward = d.key config → m.program = d.pid →
        Audit.History.Posted m d.committed ds finish → History.Linked ds posted →
        Closed (gt v.prices.yes v.prices.no) m.session v d.c.slot v.limit rows →
        posted.Perm rows →
        let x := History.ledger m d.committed
        let z := History.ledger m finish
        z.cash + v.committed.toNat + r.held.toNat =
          x.cash + z.committed.toNat + v.budget.toNat + v.veto.toNat ∧
        z.stock + r.burn.toNat = x.stock := by
  obtain ⟨_, _, v, r, read, _, amounts, settled, wrote, burn⟩ := Finish.effect d ok
  refine ⟨v, r, read, amounts, burn.supply, ?_⟩
  intro m finish ds rows posted _ key _ trace links closed perm
  refine conserved settled (selection _ _ _ _ _ _ closed) perm (History.posts trace links) ?_
  change (Reward.readBytes (d.committed.acctOrEmpty m.reward).data).pendingClaims = _
  rw [key]
  exact claims d ok wrote

private theorem sameRemainder {v : Close.View} {r s : Close.Result} {slot : UInt64}
    (a : Audit.Finish.Amounts slot v r) (b : Audit.Finish.Amounts slot v s) :
    r.committed.toNat = s.committed.toNat := by
  have sameCost := a.cost.trans b.cost.symm
  have sameHold : r.held = s.held := by rw [a.held, b.held, a.outcome, b.outcome]
  have left := a.balance
  rw [sameCost, sameHold] at left
  exact Nat.add_right_cancel (Nat.add_right_cancel (left.trans b.balance.symm))

/-- Follow a funded opening through publication, deposits, withdrawals,
postings and account closures. Both pending receipt flows remain explicit
at an arbitrary prefix. No later vault totals are assumed. -/
theorem vaultBalances (d : Audit.Finish.Call) (ok : d.ok) :
    ∃ (v : Close.View) (r : Close.Result),
      (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
      Audit.Finish.Amounts d.c.slot v r ∧
      (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + r.burn.toNat =
        (d.c.acctOrEmpty (d.key mint)).splSupply.toNat ∧
      ∀ (m : Pool) (finish : Chain) (ds : List Audit.Post.Call)
        (rows posted pending : List Flow.TicketRow) (otherQuote otherCoin : Nat),
        m.market.program = d.pid → m.market.session = d.key decision → m.market.reward = d.key config →
        m.token true = d.key escrow →
        Trace m d.committed ds finish → History.Linked ds posted →
        Closed (gt v.prices.yes v.prices.no) m.market.session v d.c.slot v.limit rows →
        (posted ++ pending).Perm rows →
        ∀ (c : Chain) (o : Opening.View) (p : Opening.Plan),
        Audit.Backing.FundedAtOpen m c o p otherQuote otherCoin →
        Audit.Backing.FundingPath m c d.c → Audit.Backing.Outside m d →
        v.budget = p.budget → v.veto = p.held → v.committed.toNat = committed m d.c →
        (Audit.History.tickets ds).Nodup ∧
        ((committed m finish : Int) = (users m finish false : Int) + r.held.toNat +
          otherQuote + (pending.map Flow.TicketRow.q).sum ∧ committed m finish ≤ held m finish false) ∧
        (held m finish true : Int) =
          (users m finish true : Int) + otherCoin + (pending.map Flow.TicketRow.c).sum := by
  obtain ⟨v, r, read, amounts, supply, balances⟩ := CustodyDelivery.balances d ok
  obtain ⟨_, _, v', r', read', _, amounts', _, wrote, _⟩ := Finish.effect d ok
  have viewEq : v' = v := Except.ok.inj (read'.symm.trans read)
  subst v'
  refine ⟨v, r, read, amounts, supply, ?_⟩
  intro m finish ds rows posted pending otherQuote otherCoin program session key escrowKey
    trace linked closed perm c o p initial path outside budget veto available
  obtain ⟨quote, coins⟩ := Backing.atPublication m d v c o p otherQuote otherCoin ok read
    program session key initial path outside budget veto available
  refine balances m finish ds rows posted pending otherQuote otherCoin program session key escrowKey
    trace linked (selection _ _ _ _ _ _ closed) perm ?_ quote coins
  unfold committed
  rw [key, claims d ok wrote]
  exact sameRemainder amounts' amounts

/-- The very same argument applies to a veto's decision book, with its
own expiry and stricter comparison. This identifies the summed order
flows with the amounts that the two-stage handler has computed. -/
theorem vetoRows (d : Audit.GovernanceVeto.Call) (ok : d.ok) :
    ∃ (s : Challenge.State) (r : Close.Result),
      Audit.GovernanceVeto.Observed d s r ∧ Audit.GovernanceVeto.Verdict s d.c.slot r ∧
      ∀ rows, Closed (Challenge.wins s) (d.key Challenge.Finish.decision) s.market d.c.slot
        s.clock.slotLimit rows → Covers rows r.spend.toNat r.burn.toNat := by
  obtain ⟨s, r, seen, verdict, _, _⟩ := GovernanceVeto.effect d ok
  refine ⟨s, r, seen, verdict, ?_⟩
  intro rows trace
  obtain ⟨_, _, _, _, _, settled⟩ := seen
  exact chosen settled (selection _ _ _ _ _ _ trace)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Conditional.Proofs.BooksHistory."
end Percolator.Conditional.Proofs.BooksHistory
