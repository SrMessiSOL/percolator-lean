import Percolator.Futarchy.Impl.GenesisFees

/-! Only fees from the book's live Core market can fund the elected LP.
    Each permissionless call takes the smaller of the available fees and
    the unfilled quote amount. The floors are independent. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Fees
open Percolator.Futarchy.Genesis.Fees.Collect
open Percolator.Rec (Market)

def GenesisFeeDestination : Prop := ∀ (a : Query.Inputs (Fin count)),
  let b := Book.readBytes (a.acct book).data
  let e := Entry.readBytes (a.acct row).data
  destination.eval a = .ok () →
    (elected (l := 1) book plan pool).eval a = .ok () ∧
    e.plan = a.key plan ∧ e.recipient = b.lpVault ∧ e.lp = 1 ∧ e.claimed = 1 ∧
    b.quote = a.key quote ∧ (Plan.readBytes (a.acct plan).data).quoteVault = a.key dest ∧
    (Spot.checkMint (l := 1) quote).eval a = .ok () ∧
    (Spot.custody (l := 1) dest quote (Book.q.lpAuthority book)).eval a = .ok ()

def GenesisFeeSource : Prop := ∀ (a : Query.Inputs (Fin count)),
  let b := Book.readBytes (a.acct book).data
  let m := Market.readBytes (a.acct market).data
  let i := (a.acct insurance).data
  source.eval a = .ok () →
    b.insProgram = a.key insProgram ∧ b.insurance = a.key insurance ∧
    byteArrayReadPubkey i 24 = a.key core ∧ byteArrayReadPubkey i 56 = a.key dex ∧
    byteArrayReadPubkey i 88 = a.key market ∧ byteArrayReadPubkey i 120 = a.key quote ∧
    byteArrayReadU64 i 160 = m.marketId ∧ m.dex = a.key dex ∧
    m.insuranceAuth = a.key insurance ∧ m.bufferAuth = b.buffer ∧ m.rewardRecipient = a.key auth

def GenesisFeeInputs : Prop := ∀ (sig : PdaSigner (Fin count)) (t : UInt64)
    (a : Query.Inputs (Fin count)) (v : Reserves),
  let p := Plan.readBytes (a.acct plan).data
  let m := Market.readBytes (a.acct market).data
  (collect sig t).read.eval a = .ok v →
    destination.eval a = .ok () ∧ source.eval a = .ok () ∧
    v = ⟨m.status, m.insurance, m.buffer, p.insuranceFloor, p.bufferFloor,
      m.rewardAccrued, byteArrayReadU64 (a.acct dest).data 64, p.quoteTarget⟩

def GenesisFeePayment : Prop := ∀ (v : Reserves) (t amount : UInt64),
  (payment v t).eval = .ok amount →
    v.status = 0 ∧ v.insuranceFloor ≤ v.insured ∧ v.bufferFloor ≤ v.buffered ∧
    0 < amount.toNat ∧ amount.toNat = min v.accrued.toNat (v.target.toNat - v.balance.toNat) ∧
    v.balance.toNat + amount.toNat ≤ v.target.toNat

def GenesisFeeInstruction : Prop := ∀ (sig : PdaSigner (Fin count)) (v : Reserves)
    (t amount : UInt64),
  Fees.authority = {tag := 0x65656667, seed1 := .account book, account := auth} ∧
  (collect sig t).compute = payment ∧ (collect sig t).after = Fees.claim.toAfterSigned sig ∧
  Fees.claim.target = .field insurance 24 ∧
  (Fees.claim.data v t amount).atoms = [.u8 21, .u64 amount] ∧
  (Fees.claim.entries v t amount).list = [(dex, false, false), (market, true, false),
    (auth, false, true), (dest, true, false), (quote, false, false), (vault, true, false),
    (token, false, false)]

def GenesisFeeBounds : Prop := ∀ (sig : PdaSigner (Fin count)) (t : UInt64),
  (collect sig t).toUpdateN.Bounded ∧ (collect sig t).toUpdateN.Safe

end Percolator.Futarchy.Audit
