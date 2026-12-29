import Percolator.Futarchy.Impl.LPRedeem

/-! The LP uses the same decision for the claim holders and the DAO. The
    arithmetic of allocation and recovery is specified in Audit.LPMath. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify Percolator.Futarchy.LP Percolator.Incentives
open Percolator.Futarchy.Spot (Pool)
open Percolator.Futarchy.Claims (Vault)

def holdings {n : Nat} (a : Query.Inputs (Fin n)) (p x y : Fin n) : Inventory :=
  let s := Pool.readBytes (a.acct p).data
  ⟨⟨s.base, s.quote, s.baseFees, s.quoteFees⟩, byteArrayReadU64 (a.acct x).data 64,
    byteArrayReadU64 (a.acct y).data 64, s.bump⟩

/-- Both phases read the same two vaults, independently of the caller. -/
def LPInventory : Prop := ∀ (n : Nat) (a : Query.Inputs (Fin n)) (p x y : Fin n) (v : Inventory),
  let s := Pool.readBytes (a.acct p).data
  (inventory p x y).eval a = .ok v →
    s.baseVault = a.key x ∧ s.quoteVault = a.key y ∧ v = holdings a p x y

/-- Each LP wallet holds the appropriate mint under the matching spot vault's authority. -/
def LPWallet : Prop := ∀ (n : Nat) (a : Query.Inputs (Fin n)) (acct vault : Fin n) (mint : Query.Key (Fin n)),
  (wallet acct vault mint).eval a = .ok () →
    byteArrayReadPubkey (a.acct acct).data 0 = mint.get a ∧
    byteArrayReadPubkey (a.acct acct).data 32 = byteArrayReadPubkey (a.acct vault).data 32 ∧
    byteArrayRead (a.acct acct).data 108 = 1

open Launch in
/-- The pending proposal, decision, collateral mints and both claim records
    agree before the DAO can enter a decision. Only idle pools can launch. -/
def LPLaunchBinding : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Opening),
  let s := Pool.readBytes (a.acct pool).data
  let d := Decision.readBytes (a.acct decision).data
  let g := GovProposal.readBytes (a.acct proposal).data
  let x := Vault.readBytes (a.acct baseClaims).data
  let y := Vault.readBytes (a.acct quoteClaims).data
  (launchHandler slot).read.eval a = .ok v →
    byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 0 ∧ d.outcome = 0 ∧
    g.passed = 0 ∧ g.pad = 0 ∧ d.proposal = a.key proposal ∧
    d.realm = s.dao ∧ d.realm = g.realm ∧ d.proposalId = g.proposalId ∧ d.endSlot = g.votingEndSlot ∧
    x.decision = a.key decision ∧ y.decision = a.key decision ∧
    x.collateralMint = s.baseMint ∧ y.collateralMint = s.quoteMint ∧
    (wallet passCoin baseVault (Vault.q.passMint baseClaims)).eval a = .ok () ∧
    (wallet failCoin baseVault (Vault.q.failMint baseClaims)).eval a = .ok () ∧
    (wallet passCash quoteVault (Vault.q.passMint quoteClaims)).eval a = .ok () ∧
    (wallet failCash quoteVault (Vault.q.failMint quoteClaims)).eval a = .ok () ∧
    (inventory pool baseVault quoteVault).eval a = .ok v.assets ∧
    v = ⟨holdings a pool baseVault quoteVault, s.minBase, s.minQuote, d.endSlot,
      a.key decision, a.key baseClaims, a.key quoteClaims,
      a.key passCoin, a.key failCoin, a.key passCash, a.key failCash⟩

open Close in
/-- Only the recorded decision can release this pool. The caller supplies
    neither the outcome nor the reserves or fees of either branch. -/
def LPCloseBinding : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Closing),
  let s := Pool.readBytes (a.acct pool).data
  let d := Decision.readBytes (a.acct decision).data
  (closeHandler slot).read.eval a = .ok v →
    byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 1 ∧
    s.decision = a.key decision ∧ d.realm = s.dao ∧
    s.passCoin = a.key passCoin ∧ byteArrayReadU64 (a.acct passCoin).data 64 = 0 ∧
    s.failCoin = a.key failCoin ∧ byteArrayReadU64 (a.acct failCoin).data 64 = 0 ∧
    s.passCash = a.key passCash ∧ byteArrayReadU64 (a.acct passCash).data 64 = 0 ∧
    s.failCash = a.key failCash ∧ byteArrayReadU64 (a.acct failCash).data 64 = 0 ∧
    (inventory pool baseVault quoteVault).eval a = .ok v.assets ∧
    v = ⟨holdings a pool baseVault quoteVault,
      ⟨s.passBase, s.passQuote, s.passBaseFees, s.passQuoteFees⟩,
      ⟨s.failBase, s.failQuote, s.failBaseFees, s.failQuoteFees⟩, d.outcome⟩

def covered (a : Inventory) (s : Leg) : Prop :=
  s.base.toNat + s.baseFees.toNat ≤ a.baseBalance.toNat ∧
  s.quote.toNat + s.quoteFees.toNat ≤ a.quoteBalance.toNat

/-- Each transition checks actual custody including accrued fees. The whole
    original ledger backs a launch. Only the winning ledger is due at close. -/
def LPBacking : Prop :=
  (∀ (slot : UInt64) (v : Opening) (t : Leg × Leg),
    ((launchHandler slot).compute v slot).eval = .ok t ↔
      slot < v.deadline ∧ covered v.assets v.assets.spot ∧
      (allocate v.assets.spot v.minBase v.minQuote).eval = .ok t) ∧
  (∀ (slot : UInt64) (v : Closing) (s : Leg),
    ((closeHandler slot).compute v slot).eval = .ok s ↔
      (recover v.assets.spot v.pass v.fail v.outcome).eval = .ok s ∧ covered v.assets s)

/-- The same half appears on each mutually exclusive branch. Opening leaves
    spot fees alone. Closing clears all bindings and both conditional ledgers. -/
def LPWrites : Prop :=
  (∀ (slot : UInt64) (v : Opening) (spot half : Leg),
    let h := launchHandler slot
    h.targets 0 = Launch.pool ∧ h.fields 0 v slot (spot, half) = Pool.set [
      .header v.assets.bump 1 0, .decision v.market, .baseClaims v.coin, .quoteClaims v.cash,
      .passCoin v.pCoin, .failCoin v.fCoin, .passCash v.pCash, .failCash v.fCash,
      .base spot.base, .quote spot.quote, .passBase half.base, .passQuote half.quote,
      .passBaseFees 0, .passQuoteFees 0, .failBase half.base, .failQuote half.quote,
      .failBaseFees 0, .failQuoteFees 0]) ∧
  (∀ (slot : UInt64) (v : Closing) (s : Leg),
    let h := closeHandler slot
    h.targets 0 = Close.pool ∧ h.fields 0 v slot s = Pool.set [
      .header v.assets.bump 0 0, .decision Pubkey.zero, .baseClaims Pubkey.zero, .quoteClaims Pubkey.zero,
      .passCoin Pubkey.zero, .failCoin Pubkey.zero, .passCash Pubkey.zero, .failCash Pubkey.zero,
      .base s.base, .quote s.quote, .baseFees s.baseFees, .quoteFees s.quoteFees,
      .passBase 0, .passQuote 0, .passBaseFees 0, .passQuoteFees 0,
      .failBase 0, .failQuote 0, .failBaseFees 0, .failQuoteFees 0])

def LPBounds : Prop := ∀ slot : UInt64,
  (launchHandler slot).toUpdateN.Bounded ∧ (launchHandler slot).toUpdateN.Safe ∧
  (closeHandler slot).toUpdateN.Bounded ∧ (closeHandler slot).toUpdateN.Safe

open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt Redeem in
/-- The pool signs only opcode 5 of this program. The decision, claim
    record and SPL destination are fixed by the active pool. -/
def LPRedemption : Prop := ∀ (isQuote : Bool) (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (p : Query.Cursor (Fin count)),
  let h := handler isQuote sig slot
  let s := Pool.readBytes (a.acct pool).data
  h.read.eval a = .ok () →
    byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 1 ∧
    s.decision = a.key decision ∧
    (if isQuote then s.quoteClaims else s.baseClaims) = a.key record ∧
    (if isQuote then s.quoteVault else s.baseVault) = a.key underlying ∧
    (if isQuote then s.passCash else s.passCoin) = a.key passTokens ∧
    (if isQuote then s.failCash else s.failCoin) = a.key failTokens ∧
    h.after () slot () p =
      invokeBoundExt .program 904 8 (p.slot thisProgram) (.u8 5 .nil)
        (.cons record true false <| .cons decision false false <| .cons authority false true <|
         .cons underlying true false <| .cons collateralMint false false <| .cons escrow true false <|
         .cons passMint true false <| .cons passTokens true false <| .cons failMint true false <|
         .cons failTokens true false <| .cons claimAuthority false false <| .cons tokenProgram false false .nil)
        (some (.checked sig)) p

def LPRedemptionBounds : Prop := ∀ (isQuote : Bool) (sig : DslPdaExt.PdaSigner (Fin Redeem.count)) (slot : UInt64),
  (Redeem.handler isQuote sig slot).toUpdateN.Bounded ∧ (Redeem.handler isQuote sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
