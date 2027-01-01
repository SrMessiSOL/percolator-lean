import Percolator.Conditional.Program
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.BurnAccepted

/-!
# Closing an original decision (19)

Eight accounts, in order: session, terms, Reward, proposal, COIN escrow,
COIN mint, Reward authority and token program. Once voting has ended, a
missing batch, a gap or a missed deadline voids the decision. Otherwise
the larger price sum wins and ties go to FAIL. Only PASS retains the veto
budget. The SPL effects below are on the committed accounts of the attempt.
They concern the COIN held in escrow and the mint's total supply.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Finish
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Close.Finish

abbrev Call := Attempt dispatch 19 count

def total (p : Wide) : Nat := p.hi.toNat * 2^64 + p.lo.toNat

def cancelled (v : Close.View) (slot : UInt64) : Bool :=
  slot >= v.limit || (v.created < v.batches || v.gap != 0)

/-- Outcome 1 is PASS, 2 is FAIL, 3 is VOID. Costs are in quote atoms
    and the burn quantities are in COIN atoms. -/
structure Amounts (slot : UInt64) (v : Close.View) (r : Close.Result) : Prop where
  ended : slot ≥ v.stop
  complete : cancelled v slot = false → v.combined = v.batches
  outcome : r.outcome = if cancelled v slot then 3 else
    if total v.prices.no < total v.prices.yes then 1 else 2
  cost : r.spend = if cancelled v slot then 0 else
    if total v.prices.no < total v.prices.yes then v.yesCost else v.noCost
  destruction : r.burn = if cancelled v slot then 0 else
    if total v.prices.no < total v.prices.yes then v.yesBurn else v.noBurn
  held : r.held = if r.outcome = 1 then v.veto else 0
  cap : r.spend.toNat ≤ v.budget.toNat
  balance : r.committed.toNat + v.budget.toNat + v.veto.toNat =
    v.committed.toNat + r.spend.toNat + r.held.toNat

/-- Words changed in the session, Reward and GVRP proposal. -/
def changes (d : Call) (v : Close.View) (r : Close.Result) :
    List (Pubkey × HandlerContract.Contract.Words) :=
  [(d.key decision, [(Session.outcomeOff, r.outcome), (Session.vetoHeldOff, r.held)]),
   (d.key config, [(Percolator.Reward.Rec.Reward.pendingClaimsOff, r.committed)]),
   (d.key proposal, (Close.publish v r).words)]

/-- With a nonzero burn, the only call is a classic SPL Burn. The escrow
    and supply equations also cover the case of no call. -/
structure Destruction (d : Call) (amount : UInt64) : Prop where
  call : if amount != 0 then ∃ made, d.calls = [made] ∧
      made.Is splTokenProgId (SplBurn.accounts (d.key escrow) (d.key mint) (d.key authority)) (SplBurn.data amount)
    else d.calls = []
  balance : (d.committed.acctOrEmpty (d.key escrow)).splAmount.toNat + amount.toNat =
    (d.c.acctOrEmpty (d.key escrow)).splAmount.toNat
  supply : (d.committed.acctOrEmpty (d.key mint)).splSupply.toNat + amount.toNat =
    (d.c.acctOrEmpty (d.key mint)).splSupply.toNat

def Exactly : Prop := Attempt.Exactly dispatch 19 count

/-- Successful delivery observes the session, decides from the two exact
    totals, writes the three records and removes precisely the winning
    purchase from the vault and from circulation. -/
def Effect : Prop := ∀ d : Call, d.ok → d.Distinct ∧
  (Close.auth.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff).matchesPda d.inputs = true ∧
  ∃ (v : Close.View) (r : Close.Result),
    (Close.readMarket decision terms config proposal escrow mint token).eval d.inputs = .ok v ∧
    v.kind < 3 ∧ Amounts d.c.slot v r ∧
    (Close.settle v d.c.slot v.limit (gt v.prices.yes v.prices.no) false).eval = .ok r ∧
    WroteBut d.c d.committed d.pid (changes d v r) (if r.burn != 0 then [d.key escrow, d.key mint] else []) ∧
    Destruction d r.burn

end Percolator.Conditional.Audit.Finish
