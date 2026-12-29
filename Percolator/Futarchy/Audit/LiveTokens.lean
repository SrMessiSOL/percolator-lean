import Percolator.Futarchy.Impl.Live

/-! A live swap names a venue and direction, never a substitute DAO vault.
    All amounts are atoms of the corresponding classic SPL mint. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Live Percolator.Futarchy.Live.Swap
open Percolator.Futarchy.Spot (Pool)
open Percolator.Futarchy.Claims (Vault)

/-- The checked payment is the one used for pricing and the token calls. -/
def LivePaymentRead : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Order),
  (swapHandler sig slot).read.eval a = .ok v → (Swap.read sig).eval a = .ok v.payment

/-- One venue at a time. The trader signs for the gross input. The active
    decision fixes the deadline, and the pool PDA signs the output. -/
def LivePayment : Prop := ∀ (sig : PdaSigner (Fin count)) (a : Query.Inputs (Fin count)) (v : Payment),
  let d := Decision.readBytes (a.acct decision).data
  let amount := fun i => byteArrayReadU64 (a.acct i).data 64
  (Swap.read sig).eval a = .ok v →
    UInt64.ofNat a.ix.size = 19 ∧
    byteArrayReadU64 (a.acct pool).data 0 >>> 40 = 1 ∧
    (Pool.readBytes (a.acct pool).data).decision = a.key decision ∧ d.outcome = 0 ∧
    byteArrayReadPubkey (a.acct source).data 32 = a.key trader ∧
    v.market = byteArrayRead a.ix 1 ∧ v.market ≤ 2 ∧
    byteArrayRead a.ix 2 ≤ 1 ∧ v.buy = (byteArrayRead a.ix 2 == 1) ∧
    v.gross = byteArrayReadU64 a.ix 3 ∧ v.minimum = byteArrayReadU64 a.ix 11 ∧
    v.deadline = d.endSlot ∧ v.bump = sig.bump ∧
    (route v.buy).eval a = .ok () ∧
    (claims inRecord inEscrow inPassMint inFailMint).eval a = .ok () ∧
    (claims outRecord outEscrow outPassMint outFailMint).eval a = .ok () ∧
    (pairs v.market v.gross (amount inPass) (amount inFail)).eval = .ok v.mergeable ∧
    v.available = (if v.market = 1 then amount outPass else amount outFail)

/-- Buys spend quote and pay base. Sells spend base and pay quote.
    Both sides use the original spot vaults and all four LP wallets. -/
def LiveRoute : Prop := ∀ (a : Query.Inputs (Fin count)) (buy : Bool),
  let s := Pool.readBytes (a.acct pool).data
  let asset := fun (quote : Bool) (r vault mint yes no : Fin count) =>
    (if quote then s.quoteClaims else s.baseClaims) = a.key r ∧
    (if quote then s.quoteVault else s.baseVault) = a.key vault ∧
    (if quote then s.quoteMint else s.baseMint) = a.key mint ∧
    (if quote then s.passCash else s.passCoin) = a.key yes ∧
    (if quote then s.failCash else s.failCoin) = a.key no
  (route buy).eval a = .ok () →
    asset buy inRecord inVault inMint inPass inFail ∧
    asset (!buy) outRecord outVault outMint outPass outFail

def LiveClaimAccounts : Prop := ∀ (a : Query.Inputs (Fin count)) (r escrow yes no : Fin count),
  let c := Vault.readBytes (a.acct r).data
  (claims r escrow yes no).eval a = .ok () →
    c.decision = a.key decision ∧ c.collateralVault = a.key escrow ∧
    c.passMint = a.key yes ∧ c.failMint = a.key no

/-- The merge uses every complete input pair after the trader's transfer.
    Only the shortfall in the selected output wallet is split. -/
def LiveFunding : Prop :=
  (∀ (market : UInt8) (gross yes no merged : UInt64),
    (pairs market gross yes no).eval = .ok merged →
    merged.toNat = if market = 0 then 0 else
      Nat.min (yes.toNat + if market = 1 then gross.toNat else 0)
              (no.toNat + if market = 2 then gross.toNat else 0)) ∧
  (∀ (market : UInt8) (out available : UInt64),
    (shortfall market out available).toNat =
      if market = 0 then 0 else out.toNat - available.toNat)

/-- The program can only ask its own claim handler to merge input (4),
    split output (3) or acknowledge zero (22). Only the LP PDA signs. -/
def LiveClaimCall : Prop := ∀ (split : Bool) (sig : PdaSigner (Fin count))
    (slot amount : UInt64) (p : Query.Cursor (Fin count)),
  let pick := fun x y => if split then x else y
  (claim split).toAfterSigned sig () slot amount p =
    invokeBoundExt .program 904 16 (p.slot thisProgram)
      (.u8 (if amount == 0 then 22 else if split then 3 else 4) (.u64 amount .nil))
      (.cons (pick outRecord inRecord) true false <| .cons decision false false <|
       .cons authority false true <| .cons (pick outVault inVault) true false <|
       .cons (pick outMint inMint) false false <| .cons (pick outEscrow inEscrow) true false <|
       .cons (pick outPassMint inPassMint) true false <| .cons (pick outPass inPass) true false <|
       .cons (pick outFailMint inFailMint) true false <| .cons (pick outFail inFail) true false <|
       .cons (pick outAuthority inAuthority) false false <| .cons tokenProgram false false .nil)
      (some (.checked sig)) p

/-- A zero rebalance accepts only a literal zero. There is no writable
    target or external call behind the acknowledgement. -/
def LiveZero : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin Claims.Move.count))
    (p : Query.Cursor (Fin Claims.Move.count)),
  let h := emptyHandler slot
  h.read.eval a = .ok () →
    UInt64.ofNat a.ix.size = 9 ∧ byteArrayReadU64 a.ix 1 = 0 ∧
    h.targets = (nofun : Fin 0 → Fin Claims.Move.count) ∧
    h.after () slot () p = pure ()

/-- Transfer the full payment into the selected venue, rebalance the two
    pairs, then send the trader's full quote from that same venue. -/
def LiveTransfers : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Order) (t : Trade) (p : Query.Cursor (Fin count)),
  let h := swapHandler sig slot
  let a := v.payment
  let receive := fun mint wallet => do
    CPI.checkTokenProg (p.slot tokenProgram)
    CPI.tokenTransferChecked (p.slot tokenProgram) (p.slot source) (p.slot mint)
      (p.slot wallet) (p.slot trader) a.gross a.inDecimals
  let send := fun mint wallet => do
    CPI.checkTokenProg (p.slot tokenProgram)
    CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot wallet) (p.slot mint)
      (p.slot dest) (p.slot authority) t.out a.outDecimals Spot.vaultTag
      (AccountView.keyPtr (p.slot pool)) a.bump
  (trader, {signer := true}) ∈ h.specs ∧ h.after v slot t p = (do
    if a.market == 0 then receive inMint inVault
    else if a.market == 1 then receive inPassMint inPass
    else receive inFailMint inFail
    (claim false).toAfterSigned sig () slot a.mergeable p
    let n := shortfall a.market t.out a.available
    (claim true).toAfterSigned sig () slot n p
    if a.market == 0 then send outMint outVault
    else if a.market == 1 then send outPassMint outPass
    else send outFailMint outFail)

/-- A live swap uses the pool's own rate and exactly the priced balances.
    With an active clock it cannot skip a due pre-trade observation. -/
def LiveExecution : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64) (v : Order) (t : Trade),
  let h := swapHandler sig slot
  let a := v.payment
  let s := t.pools.spot
  let p := t.pools.pass
  let f := t.pools.fail
  (h.compute v slot).eval = .ok t →
    slot < a.deadline ∧
    (v.interval = 0 ∨ (v.last ≤ slot ∧ slot - v.last < v.interval)) ∧
    (trade v.pools a.market a.buy a.gross a.minimum v.rate).eval = .ok t ∧
    h.targets 0 = pool ∧
    h.fields 0 v slot t = Spot.Pool.set [
      .base s.base, .quote s.quote, .baseFees s.baseFees, .quoteFees s.quoteFees,
      .passBase p.base, .passQuote p.quote, .passBaseFees p.baseFees, .passQuoteFees p.quoteFees,
      .failBase f.base, .failQuote f.quote, .failBaseFees f.baseFees, .failQuoteFees f.quoteFees]

def LiveSwapBounds : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64),
  (swapHandler sig slot).toUpdateN.Bounded ∧ (swapHandler sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
