import Percolator.Futarchy.Impl.ClaimVault
import Percolator.Futarchy.Impl.SpotPool
import Percolator.Futarchy.Impl.LPMath

/-! Like MetaDAO's launch_proposal, earmark one pair of reserves in the
    AMM ledger. No conditional SPL tokens change hands at launch. -/
set_option autoImplicit false

namespace Percolator.Futarchy.LP
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslArith
open Percolator.Futarchy.Spot (Pool idle)
open Percolator.Futarchy.Claims (Vault)
open Percolator.Incentives (GovProposal)

structure Inventory where
  spot : Leg
  baseBalance : UInt64
  quoteBalance : UInt64
  bump : UInt8

@[inline] def vaultSpec {ι : Type} : AccountSpec ι where
  minSize := 165
  exactSize := some 165

/-- The two pool vaults were paired with their mints and PDA at initialization.
    A transfer into either vault cannot increase the recorded reserve. -/
@[inline] def inventory {n : Nat} (p x y : Fin n) : Query (Fin n) 1 Inventory := do
  check (← same (Pool.q.baseVault p) (.account x)) refused
  check (← same (Pool.q.quoteVault p) (.account y)) refused
  requireKeyEqConst (.owner x) splTokenProgId refused
  requireKeyEqConst (.owner y) splTokenProgId refused
  check (← same (Pool.q.baseMint p) (.field x 0)) refused
  check (← same (Pool.q.quoteMint p) (.field y 0)) refused
  return ⟨⟨← Pool.q.base p, ← Pool.q.quote p, ← Pool.q.baseFees p, ← Pool.q.quoteFees p⟩,
    ← word x 64, ← word y 64, ← Pool.q.bump p⟩

@[inline] def backed (v : Inventory) (s : Leg) : Scalar Unit := do
  let x ← checkedAdd s.base s.baseFees
  let y ← checkedAdd s.quote s.quoteFees
  Scalar.require (x <= v.baseBalance) refused
  Scalar.require (y <= v.quoteBalance) refused

/-- Match a conditional wallet to its outcome mint and the authority of
    the corresponding initialized spot vault. -/
@[inline] def wallet {n : Nat} (acct vault : Fin n) (mint : Key (Fin n)) : Query (Fin n) 1 Unit := do
  requireKeyEqConst (.owner acct) splTokenProgId refused
  check (← same (.field acct 0) mint) refused
  check (← same (.field acct 32) (.field vault 32)) refused
  check ((← tag acct 72) == 0) refused
  check ((← byte acct 108) == 1) refused
  check ((← tag acct 109) == 0) refused
  check ((← tag acct 129) == 0) refused

accounts Launch := pool, decision, proposal, baseClaims, quoteClaims, baseVault, quoteVault,
  passCoin, failCoin, passCash, failCash

structure Opening where
  assets : Inventory
  minBase : UInt64
  minQuote : UInt64
  deadline : UInt64
  market : Pubkey
  coin : Pubkey
  cash : Pubkey
  pCoin : Pubkey
  fCoin : Pubkey
  pCash : Pubkey
  fCash : Pubkey

/-- Both claim pairs refer to the same pending decision for this DAO.
    All terms come from program records. The caller supplies no price or amount. -/
@[inline] def launchWith {n : Nat}
    (pool decision proposal baseClaims quoteClaims baseVault quoteVault
      passCoin failCoin passCash failCash : Fin n) (_ : UInt64) :
    Handler 1 (Fin n) 1 Opening (Leg × Leg) where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (decision, Decision.account {}),
    (proposal, proposalSpec false), (baseClaims, Vault.account {}), (quoteClaims, Vault.account {}),
    (baseVault, vaultSpec), (quoteVault, vaultSpec),
    (passCoin, vaultSpec), (failCoin, vaultSpec), (passCash, vaultSpec), (failCash, vaultSpec)]
  distinct := [(baseClaims, quoteClaims), (baseVault, quoteVault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    idle pool
    check ((← Decision.q.outcome decision) == 0) refused
    check (((← word decision 0) >>> 48) == 0) refused
    check ((← Decision.q.liquidityGap decision) <= 1) refused
    check ((← GovProposal.q.passed proposal) == 0) refused
    check ((← GovProposal.q.pad proposal) == 0) refused
    check ((← GovProposal.q.actionKind proposal) <= Percolator.GovernanceModule.VETO) refused
    check (← same (Decision.q.proposal decision) (.account proposal)) refused
    check (← same (Decision.q.realm decision) (Pool.q.dao pool)) refused
    check (← same (Decision.q.realm decision) (GovProposal.q.realm proposal)) refused
    check ((← Decision.q.proposalId decision) == (← GovProposal.q.proposalId proposal)) refused
    let deadline ← Decision.q.endSlot decision
    check (deadline == (← GovProposal.q.votingEndSlot proposal)) refused
    check (← same (Vault.q.decision baseClaims) (.account decision)) refused
    check (← same (Vault.q.decision quoteClaims) (.account decision)) refused
    check (← same (Vault.q.collateralMint baseClaims) (Pool.q.baseMint pool)) refused
    check (← same (Vault.q.collateralMint quoteClaims) (Pool.q.quoteMint pool)) refused
    wallet passCoin baseVault (Vault.q.passMint baseClaims)
    wallet failCoin baseVault (Vault.q.failMint baseClaims)
    wallet passCash quoteVault (Vault.q.passMint quoteClaims)
    wallet failCash quoteVault (Vault.q.failMint quoteClaims)
    return ⟨← inventory pool baseVault quoteVault, ← Pool.q.minBase pool, ← Pool.q.minQuote pool,
      deadline, ← readKey decision, ← readKey baseClaims, ← readKey quoteClaims,
      ← readKey passCoin, ← readKey failCoin, ← readKey passCash, ← readKey failCash⟩
  compute := fun v slot => do
    Scalar.require (slot < v.deadline) refused
    backed v.assets v.assets.spot
    allocate v.assets.spot v.minBase v.minQuote
  fields := fun _ v _ t => Pool.set [.header v.assets.bump 1 0,
    .decision v.market, .baseClaims v.coin, .quoteClaims v.cash,
    .passCoin v.pCoin, .failCoin v.fCoin, .passCash v.pCash, .failCash v.fCash,
    .base t.1.base, .quote t.1.quote,
    .passBase t.2.base, .passQuote t.2.quote, .passBaseFees 0, .passQuoteFees 0,
    .failBase t.2.base, .failQuote t.2.quote, .failBaseFees 0, .failQuoteFees 0]
  event := fun _ _ t => ⟨11, t.1.base, t.1.quote, t.2.base, t.2.quote⟩

open Launch in
@[inline] def launchHandler (now : UInt64) : Handler 1 (Fin count) 1 Opening (Leg × Leg) :=
  launchWith pool decision proposal baseClaims quoteClaims baseVault quoteVault
    passCoin failCoin passCash failCash now

accounts Close := pool, decision, baseVault, quoteVault, passCoin, failCoin, passCash, failCash

@[inline] def cleared {n : Nat} (acct : Fin n) (expected : Key (Fin n)) : Query (Fin n) 1 Unit := do
  check (← same expected (.account acct)) refused
  check ((← word acct 64) == 0) refused

structure Closing where
  assets : Inventory
  pass : Leg
  fail : Leg
  outcome : UInt8

open Close in
/-- Only settlement of the bound decision selects a side. Credit its fees
    separately and clear both conditional ledgers before enabling spot again. -/
@[inline] def closeHandler (_ : UInt64) : Handler 1 (Fin count) 1 Closing Leg where
  targets := fun _ => pool
  specs := [(pool, Pool.account {writable := true}), (decision, Decision.account {}),
    (baseVault, vaultSpec), (quoteVault, vaultSpec),
    (passCoin, vaultSpec), (failCoin, vaultSpec), (passCash, vaultSpec), (failCash, vaultSpec)]
  distinct := [(baseVault, quoteVault)]
  errAlias := Err.invalidArgument
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (((← word pool 0) >>> 40) == 1) refused
    check (← same (Pool.q.decision pool) (.account decision)) refused
    check (← same (Decision.q.realm decision) (Pool.q.dao pool)) refused
    cleared passCoin (Pool.q.passCoin pool)
    cleared failCoin (Pool.q.failCoin pool)
    cleared passCash (Pool.q.passCash pool)
    cleared failCash (Pool.q.failCash pool)
    return ⟨← inventory pool baseVault quoteVault,
      ⟨← Pool.q.passBase pool, ← Pool.q.passQuote pool,
        ← Pool.q.passBaseFees pool, ← Pool.q.passQuoteFees pool⟩,
      ⟨← Pool.q.failBase pool, ← Pool.q.failQuote pool,
        ← Pool.q.failBaseFees pool, ← Pool.q.failQuoteFees pool⟩,
      ← Decision.q.outcome decision⟩
  compute := fun v _ => do
    let s ← recover v.assets.spot v.pass v.fail v.outcome
    backed v.assets s
    return s
  fields := fun _ v _ s => Pool.set [.header v.assets.bump 0 0,
    .decision Pubkey.zero, .baseClaims Pubkey.zero, .quoteClaims Pubkey.zero,
    .passCoin Pubkey.zero, .failCoin Pubkey.zero, .passCash Pubkey.zero, .failCash Pubkey.zero,
    .base s.base, .quote s.quote, .baseFees s.baseFees, .quoteFees s.quoteFees,
    .passBase 0, .passQuote 0, .passBaseFees 0, .passQuoteFees 0,
    .failBase 0, .failQuote 0, .failBaseFees 0, .failQuoteFees 0]
  event := fun _ _ s => ⟨12, s.base, s.quote, s.baseFees, s.quoteFees⟩

end Percolator.Futarchy.LP
