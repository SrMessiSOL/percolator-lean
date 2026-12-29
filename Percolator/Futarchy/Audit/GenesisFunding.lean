import Percolator.Futarchy.Impl.GenesisFunding

/-! The ballot owns the pool receipts. Voting counts the original principal,
    even when one pool has since lost value or accrued fees. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Funding

/-- The book selects both pools and the Insurance program. The same leg
    determines the credited principal, receipt identity and number of shares. -/
def GenesisPosition : Prop := ∀ {n l : Nat} (book ballot owner pool receipt program : Fin n)
    (a : Query.Inputs (Fin n)) (v : Position),
  let b := Book.readBytes (a.acct book).data
  let x := Ballot.readBytes (a.acct ballot).data
  (position (l := l) book ballot owner pool receipt program).eval a = .ok v →
    x.book = a.key book ∧ x.owner = a.key owner ∧ b.insProgram = a.key program ∧
    (if v.buffer then b.buffer else b.insurance) = a.key pool ∧
    (v.linked → (if v.buffer then x.bufferReceipt else x.insuranceReceipt) = a.key receipt) ∧
    v.shares = byteArrayReadU64 (a.acct receipt).data 8 ∧
    v.nominal = (if v.buffer then x.buffer else x.insurance) ∧
    v.total = b.principal ∧ v.principal = x.principal ∧ v.votes = x.weight ∧
    v.phase = b.phase ∧ v.voteEnd = b.voteEnd ∧ v.trigger = b.triggerEnd

open Deposit in
/-- Identical voting principal for a quote atom in either pool. A top-up
    cannot replace a live receipt or change the weight of a cast vote. -/
def GenesisDeposit : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : FundingInput) (t : Increase),
  let h := depositHandler sig slot
  (h.compute v slot).eval = .ok t →
    v.pos.phase = 0 ∧ v.start ≤ slot ∧ slot < v.stop ∧ v.pos.votes = 0 ∧
    0 < v.amount ∧ (v.pos.nominal = 0 ∨ v.pos.linked) ∧
    t.total.toNat = v.pos.total.toNat + v.amount.toNat ∧
    t.principal.toNat = v.pos.principal.toNat + v.amount.toNat ∧
    t.nominal.toNat = v.pos.nominal.toNat + v.amount.toNat ∧
    h.targets 0 = book ∧ h.fields 0 v slot t = Book.set [.principal t.total] ∧
    h.targets 1 = ballot ∧ h.fields 1 v slot t = Ballot.set [.principal t.principal,
      .insurance (if v.pos.buffer then v.insurance else t.nominal),
      .buffer (if v.pos.buffer then t.nominal else v.buffer),
      .insuranceReceipt (if v.pos.buffer then v.insuranceKey else v.key),
      .bufferReceipt (if v.pos.buffer then v.key else v.bufferKey)]

open Request in
/-- Queue all shares with Insurance. Cancellation touches no voting state. -/
def GenesisQueue : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Position) (p : Query.Cursor (Fin count)),
  let h := requestHandler sig slot
  (h.compute v slot).eval = .ok () →
    v.linked ∧ 0 < v.nominal ∧ 0 < v.shares ∧
    (slot < v.voteEnd → v.votes = 0) ∧
    (v.voteEnd ≤ slot → v.phase ≠ 0 ∨ v.trigger ≤ slot) ∧
    h.after v slot () p = invokeBoundExt (.field book Book.insProgramOff) 328 72
      (p.slot program) (.u8 4 (.u64 v.shares .nil))
      (.cons pool false false <| .cons receipt true false <|
        .cons ballot false true <| .cons market false false .nil) (some (.checked sig)) p ∧
    (Funding.cancelHandler sig slot).targets = (nofun : Fin 0 → Fin count)

/-- Both exits debit the personal balance in full. Only an unvoted ballot
    can exit before the deadline. At the deadline the denominator freezes,
    and all exits wait for the winner or the end of the trigger window. -/
def GenesisDebit : Prop := ∀ (sig : PdaSigner (Fin Withdraw.count))
    (f : PdaSigner (Fin Request.count)) (slot : UInt64) (v : Redemption) (t : Decrease),
  let w := withdrawHandler sig slot
  let h := forfeitHandler f slot
  let x := v.pos
  (w.compute v slot).eval = .ok t ∨ (h.compute x slot).eval = .ok t →
    x.linked ∧ 0 < x.nominal ∧ 0 < x.shares ∧
    (slot < x.voteEnd → x.votes = 0) ∧
    (x.voteEnd ≤ slot → x.phase ≠ 0 ∨ x.trigger ≤ slot) ∧
    (slot < x.voteEnd → t.total.toNat + x.nominal.toNat = x.total.toNat) ∧
    (x.voteEnd ≤ slot → t.total = x.total) ∧
    t.principal.toNat + x.nominal.toNat = x.principal.toNat ∧
    w.fields 0 v slot t = Book.set [.principal t.total] ∧
    w.fields 1 v slot t = Ballot.set [.principal t.principal,
      .insurance (if x.buffer then t.principal else 0),
      .buffer (if x.buffer then 0 else t.principal)] ∧
    (∀ i, h.fields i x slot t = w.fields i v slot t)

open Deposit in
/-- Transfer the exact voting amount from the owner to the ballot before
    handing the same amount to the Insurance program fixed in the book. -/
def GenesisInsuranceIn : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : FundingInput) (t : Increase) (p : Query.Cursor (Fin count)),
  let h := depositHandler sig slot
  let transfer := do
    CPI.checkTokenProg (p.slot token)
    CPI.tokenTransferChecked (p.slot token) (p.slot source) (p.slot quote)
      (p.slot temp) (p.slot owner) v.amount v.decimals
  (owner, {signer := true}) ∈ h.specs ∧ h.after v slot t p = (do
    transfer
    invokeBoundExt (.field book Book.insProgramOff) 760 72 (p.slot program)
      (.u8 1 (.u64 v.amount (.u64 v.minimum .nil)))
      (.cons pool true false <| .cons receipt true v.fresh <| .cons ballot false true <|
       .cons dex true false <| .cons market true false <| .cons temp true false <|
       .cons quote false false <| .cons vault true false <| .cons token false false <|
       .cons insCore false false .nil) (some (.checked sig)) p)

open Withdraw in
/-- Redeem all recorded shares, preserving the owner's minimum payout and
    using the native buffer or insurance withdrawal instruction. -/
def GenesisInsuranceOut : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Redemption) (t : Decrease) (p : Query.Cursor (Fin count)),
  let h := withdrawHandler sig slot
  (owner, {signer := true}) ∈ h.specs ∧ h.after v slot t p =
    invokeBoundExt (.field book Book.insProgramOff) 760 72 (p.slot program)
      (.u8 (if v.pos.buffer then 8 else 2) (.u64 v.pos.shares (.u64 v.minimum .nil)))
      (.cons pool true false <| .cons receipt true false <| .cons ballot false true <|
       .cons dex false false <| .cons market true false <| .cons dest true false <|
       .cons quote false false <| .cons vault true false <| .cons token false false <|
       .cons insCore false false .nil) (some (.checked sig)) p

def GenesisFundingBounds : Prop :=
  (∀ sig slot, (depositHandler sig slot).toUpdateN.Bounded ∧ (depositHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (withdrawHandler sig slot).toUpdateN.Bounded ∧ (withdrawHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (requestHandler sig slot).toUpdateN.Bounded ∧ (requestHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (forfeitHandler sig slot).toUpdateN.Bounded ∧ (forfeitHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (Funding.cancelHandler sig slot).toUpdateN.Bounded ∧
    (Funding.cancelHandler sig slot).toUpdateN.Safe)

end Percolator.Futarchy.Audit
