import Percolator.Futarchy.Impl.ClockInit
import Percolator.Futarchy.Impl.GenesisBook
import Percolator.Futarchy.Impl.GenesisMath

/-! Install only a funded, elected spot pool. Every launch, including
    the first, checks the live mint and all outstanding COIN tickets. -/
set_option autoImplicit false
namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Spot (Pool)

@[inline] def elected {n l : Nat} (book plan pool : Fin n) : Query (Fin n) l Unit := do
  check (0 < (← Book.q.phase book)) refused
  check (← same (Book.q.winner book) (.account plan)) refused
  check (← same (Plan.q.book plan) (.account book)) refused
  check (← same (Book.q.pool book) (.account pool)) refused

accounts Install := pool, dao, baseMint, quoteMint, baseVault, quoteVault,
  baseTreasury, quoteTreasury, authority, book, plan, entry

open Install in
@[inline] def installHandler (sig : PdaSigner (Fin count)) (now : UInt64) :
    Handler 1 (Fin count) 25 Spot.Terms Unit :=
  let init := Spot.initWith pool dao baseMint quoteMint baseVault quoteVault
    baseTreasury quoteTreasury authority sig now
  { init with
    specs := (book, Book.account {}) :: (plan, Plan.account {}) :: (entry, Entry.account {}) :: init.specs
    read := do
      let t ← init.read
      elected book plan pool
      check (← same (Book.q.dao book) (.account dao)) refused
      check (← same (Book.q.mint book) (.account baseMint)) refused
      check (← same (Book.q.quote book) (.account quoteMint)) refused
      check (← same (Book.q.lpVault book) (.account baseVault)) refused
      check (← same (Plan.q.quoteVault plan) (.account quoteVault)) refused
      check (← same (Book.q.lpAuthority book) (.account authority)) refused
      check (← same (Entry.q.plan entry) (.account plan)) refused
      check (← same (Entry.q.recipient entry) (.account baseVault)) refused
      check ((← Entry.q.lp entry) == 1) refused
      check ((← Entry.q.claimed entry) == 1) refused
      check (t.x >= (← Plan.q.lpCoin plan)) refused
      check (t.y >= (← Plan.q.quoteTarget plan)) refused
      check (t.rate == (← Plan.q.feeBps plan)) refused
      return t }

accounts Launch := pool, decision, proposal, baseClaims, quoteClaims, baseVault, quoteVault,
  passCoin, failCoin, passCash, failCash, mint, book, plan

structure Gate where
  prior : Timed.Starting
  locked : UInt64
  supply : UInt64
  threshold : UInt64

open Launch in
@[inline] def timed (now : UInt64) : Handler 1 (Fin count) 1 Timed.Starting (LP.Leg × LP.Leg) :=
  Timed.startWith pool decision proposal baseClaims quoteClaims baseVault quoteVault
    passCoin failCoin passCash failCash now

open Launch in
@[inline] def gatedHandler (now : UInt64) : Handler 1 (Fin count) 1 Gate (LP.Leg × LP.Leg) where
  targets := (timed now).targets
  -- LP.inventory already requires the base vault to be owned by classic SPL.
  specs := (mint, {Spot.mintSpec (ι := Fin count) with owner := .ownerOf baseVault}) ::
    (book, Book.account {}) :: (plan, Plan.account {}) :: (timed now).specs
  distinct := (timed now).distinct
  errAlias := Err.invalidArgument
  read := do
    elected book plan pool
    check ((← lamports mint) > 0) refused
    check ((← byte mint 45) == 1) refused
    check (← same (Pool.q.baseMint pool) (.account mint)) refused
    check (← same (Book.q.mint book) (.account mint)) refused
    check (← same (Pool.q.dao pool) (Book.q.dao book)) refused
    let threshold ← Plan.q.stakeBps plan
    check (0 < threshold) refused
    let v ← (timed now).read
    return ⟨v, ← Decision.q.lockedCoin decision, ← word mint 36, threshold⟩
  compute := fun v slot => do
    requireStake v.locked v.supply v.threshold
    (timed now).compute v.prior slot
  fields := fun i v slot t => (timed now).fields i v.prior slot t
  event := fun v slot _ => ⟨11, slot, v.locked, v.supply, v.threshold⟩
end Percolator.Futarchy.Genesis
