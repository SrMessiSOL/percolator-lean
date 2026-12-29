import Percolator.Futarchy.Impl.GenesisMarkets

/-! The elected plan binds both the DAO pool and the admission test. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Genesis
open Percolator.Futarchy.Spot (Pool)

def GenesisMandate : Prop := ∀ {n l : Nat} (book plan pool : Fin n) (a : Query.Inputs (Fin n)),
  let b := Book.readBytes (a.acct book).data
  (elected (l := l) book plan pool).eval a = .ok () →
    0 < b.phase ∧ b.winner = a.key plan ∧ (Plan.readBytes (a.acct plan).data).book = a.key book ∧
    b.pool = a.key pool

open Install in
/-- The winning LP allocation must already have reached the elected vault.
    The DAO cannot install a different fee or underfund either side. -/
def GenesisInstalled : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Spot.Terms),
  let p := Plan.readBytes (a.acct plan).data
  let e := Entry.readBytes (a.acct entry).data
  let b := Book.readBytes (a.acct book).data
  (installHandler sig slot).read.eval a = .ok v →
    (elected (l := 25) book plan pool).eval a = .ok () ∧
    b.dao = a.key dao ∧ b.mint = a.key baseMint ∧ b.quote = a.key quoteMint ∧
    b.lpVault = a.key baseVault ∧ p.quoteVault = a.key quoteVault ∧ b.lpAuthority = a.key authority ∧
    e.plan = a.key plan ∧ e.recipient = a.key baseVault ∧ e.lp = 1 ∧ e.claimed = 1 ∧
    p.lpCoin ≤ v.x ∧ p.quoteTarget ≤ v.y ∧ v.rate = p.feeBps

open Launch in
/-- The numerator comes from the decision, the denominator from the live
    SPL mint and the threshold from the winner, never instruction data. -/
def GenesisLaunchInputs : Prop := ∀ (slot : UInt64) (a : Query.Inputs (Fin count)) (v : Gate),
  let b := Book.readBytes (a.acct book).data
  let s := Pool.readBytes (a.acct pool).data
  (gatedHandler slot).read.eval a = .ok v →
    (timed slot).read.eval a = .ok v.prior ∧ (elected (l := 1) book plan pool).eval a = .ok () ∧
    s.baseMint = a.key mint ∧ b.mint = a.key mint ∧ s.dao = b.dao ∧
    v.locked = (Decision.readBytes (a.acct decision).data).lockedCoin ∧
    v.supply = byteArrayReadU64 (a.acct mint).data 36 ∧
    v.threshold = (Plan.readBytes (a.acct plan).data).stakeBps ∧ 0 < v.threshold

/-- Exactly the timed market launch plus the inclusive, full precision
    stake threshold. No partial contribution is rounded up. -/
def GenesisAdmission : Prop := ∀ (slot : UInt64) (v : Gate) (pair : LP.Leg × LP.Leg),
  ((gatedHandler slot).compute v slot).eval = .ok pair ↔
    0 < v.supply.toNat ∧ v.threshold.toNat ≤ 10000 ∧
    v.supply.toNat * v.threshold.toNat ≤ v.locked.toNat * 10000 ∧
    ((timed slot).compute v.prior slot).eval = .ok pair

def GenesisMarketBounds : Prop := ∀ (sig : PdaSigner (Fin Install.count)) (slot : UInt64),
  (installHandler sig slot).toUpdateN.Bounded ∧ (installHandler sig slot).toUpdateN.Safe ∧
  (gatedHandler slot).toUpdateN.Bounded ∧ (gatedHandler slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
