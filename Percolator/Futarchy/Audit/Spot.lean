import Percolator.Futarchy.Impl.SpotTrade

/-!
# Direct spot trading between decisions

These promises concern the declared reads, computation, pool writes and requested
SPL transfers. Transfer execution and transaction rollback are separate concerns.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator.Futarchy.Spot

open Swap in
/-- The caller chooses the input and minimum output. The idle pool supplies the
    pricing reserves, fee rate, fee balance, mints and vaults for this direction. -/
def SpotOrder : Prop := ∀ (buy : Bool) (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Order),
  let p := Pool.readBytes (a.acct pool).data
  (handler buy sig slot).read.eval a = .ok v ↔
    UInt64.ofNat a.ix.size = 17 ∧ byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 0 ∧
    p.baseMint = a.key (if buy then mintOut else mintIn) ∧
    p.quoteMint = a.key (if buy then mintIn else mintOut) ∧
    p.baseVault = a.key (if buy then vaultOut else vaultIn) ∧
    p.quoteVault = a.key (if buy then vaultIn else vaultOut) ∧
    0 < p.base ∧ 0 < p.quote ∧
    ⟨byteArrayReadU64 a.ix 1, byteArrayReadU64 a.ix 9, p.bps,
      if buy then p.quote else p.base, if buy then p.base else p.quote,
      if buy then p.quoteFees else p.baseFees, byteArrayRead (a.acct mintIn).data 44,
      byteArrayRead (a.acct mintOut).data 44, sig.bump⟩ = v

/-- The exact acceptance condition, in unbounded arithmetic. The minimum applies
    to the amount the trader receives, after the fee and both roundings. -/
def SpotPrice : Prop := ∀ (buy : Bool) (sig : PdaSigner (Fin Swap.count)) (slot : UInt64)
    (v : Order) (t : Trade),
  ((Swap.handler buy sig slot).compute v slot).eval = .ok t ↔
    v.rate.toNat ≤ 10000 ∧ t.net.toNat = v.gross.toNat * (10000 - v.rate.toNat) / 10000 ∧
    0 < v.x.toNat + t.net.toNat ∧ v.x.toNat + t.net.toNat < 2 ^ 64 ∧
    t.out.toNat = t.net.toNat * v.y.toNat / (v.x.toNat + t.net.toNat) ∧
    0 < t.out ∧ v.minimum ≤ t.out ∧
    t.fees.toNat = v.accrued.toNat + (v.gross.toNat - t.net.toNat)

/-- With live reserves the trader cannot drain the pool or decrease its product.
    Every input atom is accounted for. The DAO gets the full rounded-up fee. -/
def SpotBalances : Prop := ∀ (buy : Bool) (sig : PdaSigner (Fin Swap.count)) (slot : UInt64)
    (v : Order) (t : Trade), 0 < v.x → 0 < v.y →
  ((Swap.handler buy sig slot).compute v slot).eval = .ok t →
    0 < v.y - t.out ∧
    v.x.toNat * v.y.toNat ≤ (v.x + t.net).toNat * (v.y - t.out).toNat ∧
    (v.x + t.net).toNat + t.fees.toNat = v.x.toNat + v.accrued.toNat + v.gross.toNat ∧
    (v.y - t.out).toNat + t.out.toNat = v.y.toNat ∧
    t.fees.toNat = v.accrued.toNat + (v.gross.toNat * v.rate.toNat + 9999) / 10000

open Swap in
/-- Only the pool's two reserves and the input fee balance change. The trader
    pays gross and the pool PDA pays exactly the computed output. -/
def SpotWrites : Prop := ∀ (buy : Bool) (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Order) (t : Trade) (p : Query.Cursor (Fin count)),
  let h := handler buy sig slot
  h.targets 0 = pool ∧
  h.fields 0 v slot t = (if buy then Pool.set [.base (v.y - t.out), .quote (v.x + t.net), .quoteFees t.fees]
    else Pool.set [.base (v.x + t.net), .quote (v.y - t.out), .baseFees t.fees]) ∧
  h.after v slot t p = (do
    (do CPI.checkTokenProg (p.slot tokenProgram)
        CPI.tokenTransferChecked (p.slot tokenProgram) (p.slot source) (p.slot mintIn)
          (p.slot vaultIn) (p.slot trader) v.gross v.inDecimals)
    CPI.checkTokenProg (p.slot tokenProgram)
    CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot vaultOut) (p.slot mintOut)
      (p.slot dest) (p.slot authority) t.out v.outDecimals vaultTag
      (AccountView.keyPtr (p.slot pool)) v.bump)

open Sweep in
/-- Collection requires the recorded vault, mint and DAO treasury. Only this
    asset's fees are cleared. The PDA pays the full amount to the treasury. -/
def SpotCollection : Prop := ∀ (isQuote : Bool) (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Claim) (p : Query.Cursor (Fin count)),
  let h := handler isQuote sig slot
  let r := Pool.readBytes (a.acct pool).data
  h.read.eval a = .ok v →
    (if isQuote then r.quoteMint else r.baseMint) = a.key mint ∧
    (if isQuote then r.quoteVault else r.baseVault) = a.key vault ∧
    (if isQuote then r.quoteTreasury else r.baseTreasury) = a.key treasury ∧
    byteArrayReadPubkey (a.acct treasury).data 32 = r.dao ∧
    0 < v.amount ∧ v.amount = (if isQuote then r.quoteFees else r.baseFees) ∧
    h.targets 0 = pool ∧
    h.fields 0 v slot () = (if isQuote then Pool.set [.quoteFees 0] else Pool.set [.baseFees 0]) ∧
    h.after v slot () p = (do
      CPI.checkTokenProg (p.slot tokenProgram)
      CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot vault) (p.slot mint)
        (p.slot treasury) (p.slot authority) v.amount v.decimals vaultTag
        (AccountView.keyPtr (p.slot pool)) sig.bump)

end Percolator.Futarchy.Audit
