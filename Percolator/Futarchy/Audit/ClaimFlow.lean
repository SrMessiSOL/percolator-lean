import Percolator.Futarchy.Impl.ClaimTrade

/-!
# Conditional vault handlers

These promises bind the plan to the decision, the vault and the user's token
accounts. They specify the requested SPL calls, up to the point of execution.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Claims Percolator.Futarchy.Claims.Move

/-- Every accepted read uses the recorded decision, escrow and mints. The three
    token accounts belong to the same user. The amount query cannot supply an
    outcome, a token balance or a locked balance. -/
def ClaimInputs : Prop := ∀ (l : UInt64) (op : UInt8) (q : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Balances),
  let r := Vault.readBytes (a.acct record).data
  let d := Decision.readBytes (a.acct decision).data
  let ownedByUser := fun (wallet mint : Fin count) =>
    byteArrayReadPubkey (a.acct wallet).data 0 = a.key mint ∧
    byteArrayReadPubkey (a.acct wallet).data 32 = a.key user
  (handler (l := l) op q sig slot).read.eval a = .ok v →
    UInt64.ofNat a.ix.size = l ∧ byteArrayReadU64 (a.acct record).data 0 >>> 40 = 0 ∧
    r.decision = a.key decision ∧ r.collateralMint = a.key collateralMint ∧
    r.collateralVault = a.key escrow ∧ r.passMint = a.key passMint ∧ r.failMint = a.key failMint ∧
    ownedByUser underlying collateralMint ∧ ownedByUser passTokens passMint ∧ ownedByUser failTokens failMint ∧
    q.eval a = .ok v.amount ∧ v.locked = r.locked ∧ v.outcome = d.outcome ∧
    v.pass = byteArrayReadU64 (a.acct passTokens).data 64 ∧
    v.fail = byteArrayReadU64 (a.acct failTokens).data 64 ∧
    v.decimals = byteArrayRead (a.acct collateralMint).data 44 ∧ v.bump = sig.bump

/-- The handler requires a program decision record and the user's signature.
    Its only ledger update replaces the vault's locked balance with the plan's. -/
def ClaimWrites : Prop := ∀ (l : UInt64) (op : UInt8) (q : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (slot : UInt64) (v : Balances) (t : Plan),
  let h := handler (l := l) op q sig slot
  (decision, Decision.account {}) ∈ h.specs ∧ (user, {signer := true}) ∈ h.specs ∧
    (h.compute v slot).eval = (plan op v).eval ∧
    h.targets 0 = record ∧ h.fields 0 v slot t = Vault.set [.locked t.locked]

/-- Split and merge lock or release the requested amount in exchange for
    identical quantities of each claim. Neither can act on a final decision. -/
def ClaimPairs : Prop := ∀ (issue : Bool) (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Balances) (t : Plan),
  let h := if issue then Move.split sig slot else Move.merge sig slot
  let amount := byteArrayReadU64 a.ix 1
  let before := (Vault.readBytes (a.acct record).data).locked.toNat
  h.read.eval a = .ok v → (h.compute v slot).eval = .ok t →
    (Decision.readBytes (a.acct decision).data).outcome = 0 ∧
    0 < amount ∧ t.pay = amount ∧ t.pass = amount ∧ t.fail = amount ∧
    (if issue then t.locked.toNat = before + amount.toNat
     else t.locked.toNat + amount.toNat = before)

/-- The redemption handler consumes both current token balances. The recorded
    decision alone picks the winning balance, which is paid in full. -/
def ClaimPayout : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Balances) (t : Plan),
  let h := Move.redeem sig slot
  let outcome := (Decision.readBytes (a.acct decision).data).outcome
  let yes := byteArrayReadU64 (a.acct passTokens).data 64
  let no := byteArrayReadU64 (a.acct failTokens).data 64
  h.read.eval a = .ok v → (h.compute v slot).eval = .ok t →
    (outcome = 1 ∨ outcome = 2) ∧ t.pass = yes ∧ t.fail = no ∧
    t.pay = (if outcome = 1 then yes else no) ∧
    t.locked.toNat + t.pay.toNat = (Vault.readBytes (a.acct record).data).locked.toNat

/-- A split takes collateral before the PDA mints. A merge or redemption burns
    both claims with the user's signature before the PDA releases collateral. -/
def ClaimTransfers : Prop := ∀ (l : UInt64) (op : UInt8) (q : Query (Fin count) l.toNat UInt64)
    (sig : PdaSigner (Fin count)) (slot : UInt64) (v : Balances) (t : Plan) (p : Query.Cursor (Fin count)),
  let mintTo := fun (mint wallet : Fin count) (n : UInt64) =>
    invokeBoundExt (.const splTokenProgId) 256 16 (p.slot tokenProgram)
      (IxBytes.u8 7 (IxBytes.u64 n IxBytes.nil))
      (BoundEntries.cons mint true false <| BoundEntries.cons wallet true false <|
        BoundEntries.cons authority false true BoundEntries.nil) (some (.checked sig)) p
  let burn := fun (wallet mint : Fin count) (n : UInt64) =>
    invokeBoundExt (.const splTokenProgId) 256 16 (p.slot tokenProgram)
      (IxBytes.u8 8 (IxBytes.u64 n IxBytes.nil))
      (BoundEntries.cons wallet true false <| BoundEntries.cons mint true false <|
        BoundEntries.cons user false true BoundEntries.nil) none p
  (handler (l := l) op q sig slot).after v slot t p =
    if op = 3 then do
      (do CPI.checkTokenProg (p.slot tokenProgram)
          CPI.tokenTransferChecked (p.slot tokenProgram) (p.slot underlying) (p.slot collateralMint)
            (p.slot escrow) (p.slot user) t.pay v.decimals)
      mintTo passMint passTokens t.pass
      mintTo failMint failTokens t.fail
    else do
      burn passTokens passMint t.pass
      burn failTokens failMint t.fail
      CPI.checkTokenProg (p.slot tokenProgram)
      CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot escrow) (p.slot collateralMint)
        (p.slot underlying) (p.slot authority) t.pay v.decimals vaultTag (AccountView.keyPtr (p.slot record)) v.bump

end Percolator.Futarchy.Audit
