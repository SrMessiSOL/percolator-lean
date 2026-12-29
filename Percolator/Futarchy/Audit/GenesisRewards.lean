import Percolator.Futarchy.Impl.GenesisRewards

/-! Reward access is tied to a voter and one of the two receipts recorded
    in the ballot. Incentives controls epoch eligibility, scoring and minting. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Rewards
open Percolator.Incentives (ReceiptCheckpoint IncentiveTarget)

def GenesisRewardOwner : Prop := ∀ {n l : Nat} (book ballot owner cfg target receipt inc : Fin n)
    (a : Query.Inputs (Fin n)),
  let b := Book.readBytes (a.acct book).data
  let x := Ballot.readBytes (a.acct ballot).data
  let t := IncentiveTarget.readBytes (a.acct target).data
  (linked (l := l) book ballot owner cfg target receipt inc).eval a = .ok () →
    x.book = a.key book ∧ x.owner = a.key owner ∧ b.incProgram = a.key inc ∧
    b.distributor = a.key cfg ∧ t.cfg = a.key cfg ∧ t.receiptProgram = b.insProgram ∧
    ((x.insuranceReceipt = a.key receipt ∧ t.targetKey = b.insurance) ∨
     (x.bufferReceipt = a.key receipt ∧ t.targetKey = b.buffer))

def GenesisRewardCheckpoint : Prop := ∀ {n l : Nat} (cfg ballot target receipt checkpoint : Fin n)
    (a : Query.Inputs (Fin n)),
  let c := ReceiptCheckpoint.readBytes (a.acct checkpoint).data
  (recorded (l := l) cfg ballot target receipt checkpoint).eval a = .ok () →
    c.cfg = a.key cfg ∧ c.owner = a.key ballot ∧ c.target = a.key target ∧
    c.receiptKey = a.key receipt

open Rewards.Claim in
def GenesisRewardDestination : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)),
  let b := Book.readBytes (a.acct book).data
  (Rewards.claimHandler sig slot).read.eval a = .ok () →
    (linked (l := 1) book ballot owner cfg target receipt inc).eval a = .ok () ∧
    (recorded (l := 1) cfg ballot target receipt checkpoint).eval a = .ok () ∧
    b.mint = a.key mint ∧ b.mintAuthority = a.key auth ∧
    byteArrayReadPubkey (a.acct dest).data 0 = a.key mint ∧
    byteArrayReadPubkey (a.acct dest).data 32 = a.key owner

open Rewards.Open in
def GenesisRewardOpenCall : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (p : Query.Cursor (Fin count)),
  let h := openHandler sig slot
  (owner, {signer := true}) ∈ h.specs ∧ h.after () slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 472 8 (p.slot inc) (.u8 13 .nil)
      (.cons cfg false false <| .cons target false false <| .cons checkpoint true false <|
       .cons receipt false false <| .cons ballot true true <| .cons system false false .nil)
      (some (.checked sig)) p

open Rewards.Submit in
def GenesisRewardSubmitCall : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (flag : UInt8) (p : Query.Cursor (Fin count)),
  let h := submitHandler sig slot
  (owner, {signer := true}) ∈ h.specs ∧ h.after flag slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 472 8 (p.slot inc) (.u8 2 (.u8 flag .nil))
      (.cons cfg false false <| .cons target false false <| .cons pool true false <|
       .cons checkpoint true false <| .cons receipt false false <| .cons ballot false true .nil)
      (some (.checked sig)) p

open Rewards.Claim in
def GenesisRewardClaimCall : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (p : Query.Cursor (Fin count)),
  let h := Rewards.claimHandler sig slot
  (owner, {signer := true}) ∈ h.specs ∧ h.after () slot () p =
    invokeBoundExt (.field book Book.incProgramOff) 616 8 (p.slot inc) (.u8 3 .nil)
      (.cons cfg false false <| .cons pool true false <| .cons checkpoint true false <|
       .cons ballot false true <| .cons mint true false <| .cons dest true false <|
       .cons auth false false <| .cons token false false .nil) (some (.checked sig)) p

def GenesisRewardBounds : Prop :=
  (∀ sig slot, (openHandler sig slot).toUpdateN.Bounded ∧ (openHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (submitHandler sig slot).toUpdateN.Bounded ∧ (submitHandler sig slot).toUpdateN.Safe) ∧
  (∀ sig slot, (Rewards.claimHandler sig slot).toUpdateN.Bounded ∧
    (Rewards.claimHandler sig slot).toUpdateN.Safe)

end Percolator.Futarchy.Audit
