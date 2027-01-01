import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.TransactionHandlerTransfer
import Percolator.Conditional.Program

/-!
# Position creation and collateral (10–14)

One address per decision and trader. A withdrawal empties the selected
balance. It requires either cancellation or a result with no tickets left
to post. Deposit and withdrawal both require the trader's signature.

The two conservation equations use the wallet and escrow in the committed
transaction and the position read back after it. They apply separately
to quote and COIN. No transfer may change Reward's free budget.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.Custody
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Custody
open Percolator.Reward.Rec (Reward)

svm_call Create accounts Custody.Open entry Percolator.Conditional.dispatch opcode 10
  records position : Position, decision : Session

def blank (decision user : Pubkey) : Position :=
  ⟨decision, user, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def CreatedPosition : Prop := Create.ExactlyThisManyAccounts ∧ ∀ d : Create, d.ok →
  d.Distinct ∧ d.ix.size = 1 ∧ d.user.signed ∧ d.payer.signed ∧
  d.decision.before.outcome = 0 ∧ d.c.slot < d.decision.before.endSlot ∧
  AtCanonical (u32ToLeBytes 0x534F5042 ++ pubkeyToBytes d.decision.key ++ pubkeyToBytes d.user.key)
    d.pid d.position.key ∧ New d.c.rent d.pid Position.size d.position ∧
  Paid d.payer (missing d.c.rent d.position Position.size) ∧
  d.position.after = blank d.decision.key d.user.key ∧
  (∀ call ∈ d.calls, call.programIs systemProgId) ∧ d.OnlyChanges [d.payer.key, d.position.key]

open Percolator.Conditional.Custody.Move

abbrev Call (op : UInt8) := Attempt dispatch op count

def balance (coin : Bool) (p : Position) : UInt64 := if coin then p.stock else p.cash

def update (coin : Bool) (p : Position) (amount : UInt64) : Position :=
  if coin then { p with stock := amount } else { p with cash := amount }

def source (out : Bool) := if out then vault else wallet
def destination (out : Bool) := if out then wallet else vault
def signer (out : Bool) := if out then authority else user

variable {op : UInt8} (d : Call op)

def trader := d.account position Position.readBytes
def session := d.account decision Session.readBytes
def reward := d.account config Reward.readBytes

/-- No address of the collateral transfer is selected by an order. -/
structure Bound (coin : Bool) : Prop where
  userSigned : d.key user ∈ d.sg
  checked : (rewardAuthority.storedBump config Reward.pdaBumpOff).matchesPda d.inputs = true
  market : (trader d).before.decision = d.key decision
  owner : (trader d).before.user = d.key user
  budget : (session d).before.reward = d.key config
  asset : (if coin then (reward d).before.targetMint else (reward d).before.quoteMint) = d.key mint
  escrow : (if coin then (reward d).before.targetEscrow else (reward d).before.quoteVault) = d.key vault
  walletOwner : (d.c.acctOrEmpty (d.key wallet)).splOwner = d.key user
  vaultOwner : (d.c.acctOrEmpty (d.key vault)).splOwner = d.key authority
  funded : (d.c.acctOrEmpty (d.key vault)).lamports ≠ 0

def Units (c : Chain) (i : Fin count) : Nat := (c.acctOrEmpty (d.key i)).splAmount.toNat

structure Movement (coin out : Bool) (amount : UInt64) : Prop where
  positive : 0 < amount
  rule : if out then
      d.ix.size = 1 ∧ ((session d).before.outcome = 3 ∨
        (((session d).before.outcome = 1 ∨ (session d).before.outcome = 2) ∧ (trader d).before.pending = 0)) ∧
      amount = balance coin (trader d).before ∧ (trader d).after = update coin (trader d).before 0
    else
      d.ix.size = 9 ∧ (session d).before.outcome = 0 ∧ d.c.slot < (session d).before.endSlot ∧
      amount = byteArrayReadU64 d.ix 1 ∧
      (trader d).after = update coin (trader d).before (balance coin (trader d).before + amount)
  instruction : ∃ call, d.calls = [call] ∧ call.Is splTokenProgId
    [(d.key (source out), true, false), (d.key mint, false, false),
      (d.key (destination out), true, false), (d.key (signer out), false, true)]
    (CallRecord.transferCheckedData amount (byteArrayRead (d.c.acctOrEmpty (d.key mint)).data 44))
  moved : Transferred d.c d.committed (d.key mint) (d.key (source out)) (d.key (destination out))
    (d.key (signer out)) amount
  walletTotal : Units d d.committed wallet + (balance coin (trader d).after).toNat =
    Units d d.c wallet + (balance coin (trader d).before).toNat
  backing : Units d d.committed vault + (balance coin (trader d).before).toNat =
    Units d d.c vault + (balance coin (trader d).after).toNat
  configData : (reward d).OnlyDataChanges
  configUpdate : (reward d).after = { (reward d).before with pendingClaims := (reward d).after.pendingClaims }
  liability : (reward d).after.pendingClaims.toNat + (if coin then 0 else (trader d).before.cash.toNat) =
    (reward d).before.pendingClaims.toNat + (if coin then 0 else (trader d).after.cash.toNat)

def Effect (opcode : UInt8) (coin out : Bool) : Prop :=
  Attempt.Exactly dispatch opcode count ∧ ∀ a : Call opcode, a.ok →
    a.Distinct ∧ Bound a coin ∧ a.OnlyChanges [a.key position, a.key wallet, a.key vault, a.key config] ∧
    (trader a).OnlyDataChanges ∧ ∃ amount, Movement a coin out amount

def Deposits : Prop := Effect 11 false false ∧ Effect 12 true false
def Withdrawals : Prop := Effect 13 false true ∧ Effect 14 true true
def Promises : Prop := CreatedPosition ∧ Deposits ∧ Withdrawals

end Percolator.Conditional.Audit.Custody
