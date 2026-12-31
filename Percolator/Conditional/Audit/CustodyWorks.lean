import Percolator.Conditional.Audit.Custody
import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.HandlerMeetsTransfer

/-!
# Necessary checks and sufficient conditions for 10–14

Meets includes the exact account count, distinct accounts, the specified
record checks, and successful read and computation on the actual inputs.
The reverse direction uses the SDK's sufficient creation or SPL conditions.
CanCreate includes usual rent and funding. CanSend covers the classic
program, signed authorization, writable accounts and transferable funds.
It does not promise success for every transfer SPL might accept.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.CustodyWorks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt
open Percolator.Conditional.Custody Percolator.Conditional.Custody.Move
open Percolator.Conditional.Audit.Custody

abbrev check := rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff

abbrev MoveHandler (length : UInt64) :=
  PdaSigner (Fin count) → UInt64 → Handler 1 (Fin count) length View Plan

def Ready (d : Create) : Prop :=
  d.Meets (openHandler d.c.slot) ∧ createPosition.address.matchesPda d.inputs = true

def Checks {length : UInt64} (op : UInt8) (h : MoveHandler length) : Prop :=
  ∀ d : Call op, d.ok → length.toNat ≤ d.ix.size ∧
    d.Meets (h (check.signer d.inputs) d.c.slot) ∧ check.matchesPda d.inputs = true

def Sends {length : UInt64} (op : UInt8) (h : MoveHandler length)
    (spl : SplTransferCall (Fin count) View Plan) : Prop :=
  ∀ d : Call op,
    let g := h (check.signer d.inputs) d.c.slot
    length.toNat ≤ d.ix.size → d.Meets g → check.bounded d.inputs → check.matchesPda d.inputs = true →
    (∀ v r, g.read.eval d.inputs = .ok v → (g.compute v d.c.slot).eval = .ok r →
      Handler.CanSend spl d.inputs d.sg v r) → d.ok

def OnlyIf : Prop :=
  (∀ d : Create, d.ok → Ready d) ∧ Checks 11 putQuote ∧ Checks 12 putCoin ∧
    Checks 13 takeQuote ∧ Checks 14 takeCoin

def Works : Prop :=
  (∀ d : Create, Ready d → createPosition.CanCreate d.inputs d.sg d.c.rent → d.ok) ∧
    Sends 11 putQuote deposit ∧ Sends 12 putCoin deposit ∧
    Sends 13 takeQuote withdraw ∧ Sends 14 takeCoin withdraw

def Promises : Prop := OnlyIf ∧ Works

end Percolator.Conditional.Audit.CustodyWorks
