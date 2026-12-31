import Percolator.Conditional.Audit.Custody
import Percolator.Conditional.Audit.History
import Percolator.Conditional.Audit.Cleanup

/-!
# Two vaults, one decision and interleaved collateral and posting calls

A fixed list identifies the positions counted for the decision. Wallets,
ticket accounts, Reward and the two vaults have separate roles. Both vaults
hold ordinary tokens, not wrapped SOL. A trace records every successful
call in this scope. Slots may advance between calls.

A transfer changes the vault and the corresponding position equally.
A quote transfer also changes Reward's outstanding claims by that amount.
Posting a ticket releases its quote fee from those claims.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.CustodyHistory
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Custody.Move Percolator.Conditional.Audit.History

structure Pool where
  market : Market
  token : Bool → Pubkey
  external : ∀ side, token side ∉ market.positions
  distinct : ∀ side, token side ≠ market.reward
  apart : token false ≠ token true

def opcode (coin out : Bool) : UInt8 :=
  if out then (if coin then 14 else 13) else (if coin then 12 else 11)

structure Here (m : Pool) (coin out : Bool) (d : Custody.Call (opcode coin out)) : Prop where
  program : d.pid = m.market.program
  session : d.key decision = m.market.session
  reward : d.key config = m.market.reward
  member : d.key position ∈ m.market.positions
  walletOutside : d.key wallet ∉ m.market.positions
  walletSeparate : ∀ side, d.key wallet ≠ m.token side
  escrow : d.key vault = m.token coin
  ordinary : (d.c.acctOrEmpty (d.key vault)).splIsNative = 0

/-- The records and two vaults whose token balances this trace follows. -/
def Tracked (m : Pool) (k : Pubkey) : Prop :=
  k ∈ m.market.positions ∨ k = m.market.reward ∨ ∃ side, k = m.token side

/-- Keep a closing record separate from token obligations. No restriction
    is needed on the account receiving the refund in lamports. -/
inductive Cleaning (m : Pool) : Chain → Chain → Prop where
  | ticket {c : Chain} (d : Cleanup.Receipt)
      (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k)
      (program : d.pid = m.market.program) (session : d.decision.key = m.market.session)
      (receipt : ¬ Tracked m d.ticket.key) (book : ¬ Tracked m d.book.key)
      (ok : d.ok) : Cleaning m c d.after
  | book {c : Chain} (d : Cleanup.Ledger)
      (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k)
      (program : d.pid = m.market.program) (session : d.decision.key = m.market.session)
      (book : ¬ Tracked m d.book.key) (ok : d.ok) : Cleaning m c d.after

inductive Trace (m : Pool) : Chain → List Post.Call → Chain → Prop where
  | nil (c : Chain) : Trace m c [] c
  | clean {c next last : Chain} {ds : List Post.Call}
      (step : Cleaning m c next) (tail : Trace m next ds last) : Trace m c ds last
  | transfer {c last : Chain} {ds : List Post.Call} (coin out : Bool) (d : Custody.Call (opcode coin out))
      (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : Here m coin out d)
      (ok : d.ok) (tail : Trace m d.after ds last) : Trace m c ds last
  | post {c last : Chain} {ds : List Post.Call} (d : Post.Call)
      (same : ∀ k, d.c.acctOrEmpty k = c.acctOrEmpty k) (here : ForMarket m.market d)
      (outside : ∀ side, d.ticket.key ≠ m.token side)
      (ok : d.ok) (tail : Trace m d.after ds last) : Trace m c (d :: ds) last

def held (m : Pool) (c : Chain) (coin : Bool) : Nat := (c.acctOrEmpty (m.token coin)).splAmount.toNat

def users (m : Pool) (c : Chain) (coin : Bool) : Nat :=
  (m.market.positions.map fun k =>
    (Custody.balance coin (Position.readBytes (c.acctOrEmpty k).data)).toNat).sum

/-- Quote owed to users, outstanding auction claims and held budgets. -/
def committed (m : Pool) (c : Chain) : Nat :=
  (Percolator.Reward.Rec.Reward.readBytes (c.acctOrEmpty m.market.reward).data).pendingClaims.toNat

/-- Quote in the vault beyond those obligations, including any active Reward pot. -/
def slack (m : Pool) (c : Chain) : Int := (held m c false : Int) - committed m c

def gap (m : Pool) (c : Chain) (coin : Bool) : Int :=
  ((if coin then held m c true else committed m c) : Int) - (users m c coin : Int)

def ticketFlow (coin : Bool) (d : Post.Call) : Int :=
  ((Custody.balance coin d.position.after).toNat : Int) - (Custody.balance coin d.position.before).toNat +
    (if coin then 0 else (d.config.before.pendingClaims.toNat : Int) - d.config.after.pendingClaims.toNat)

/-- Deposits and withdrawals cannot create a gap. This equation holds at
    every prefix and accounts for each posted ticket exactly when it runs. -/
def Conserved : Prop := ∀ (m : Pool) (c last : Chain) (ds : List Post.Call), Trace m c ds last →
  ∀ coin, gap m c coin = gap m last coin + (ds.map (ticketFlow coin)).sum

def released (d : Post.Call) : Nat :=
  d.config.before.pendingClaims.toNat - d.config.after.pendingClaims.toNat

/-- Transfers and rent refunds preserve the vault's excess over its claims.
    Only a posted ticket's fee increases it, once for each posting. -/
def Slack : Prop := ∀ (m : Pool) (c last : Chain) (ds : List Post.Call), Trace m c ds last →
  slack m last = slack m c + ((ds.map released).sum : Int)

/-- Deposits, withdrawals and rent refunds interleaved between postings
    cannot make a spent receipt available for a second posting. -/
def NoReplay : Prop := ∀ (m : Pool) (c last : Chain) (ds : List Post.Call), Trace m c ds last →
  (tickets ds).Nodup ∧ ∀ k ∈ tickets ds, ticketUnused c k

end Percolator.Conditional.Audit.CustodyHistory
