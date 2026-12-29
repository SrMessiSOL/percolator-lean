import Percolator.Futarchy.Impl.GenesisOpen

/-! Genesis starts from the entire initial issue and two linked risk pools.
    Its slot windows and the per-owner ballot are fixed at creation. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Genesis

/-- Each boundary is exact in natural numbers. A schedule that would wrap is rejected. -/
def GenesisCalendar : Prop := ∀ (sig : PdaSigner (Fin Begin.count)) (a : Issue)
    (slot : UInt64) (c : Calendar),
  ((Begin.handler sig slot).compute a slot).eval = .ok c ↔
    slot ≤ a.start ∧ 0 < a.width ∧ a.width ≤ a.delay ∧ 0 < a.duration ∧
    c.depositEnd.toNat = a.start.toNat + a.width.toNat ∧
    c.voteEnd.toNat = a.start.toNat + a.delay.toNat ∧
    c.triggerEnd.toNat = c.voteEnd.toNat + a.width.toNat

open Begin in
/-- Both pools belong to one DEX, Core, market, quote mint and generation. -/
def GenesisLinkedPools : Prop := ∀ (a : Query.Inputs (Fin count)),
  let i := (a.acct insurance).data
  let b := (a.acct buffer).data
  linked.eval a = .ok () →
    byteArrayRead i 5 = 0 ∧ byteArrayRead b 5 = 1 ∧
    byteArrayReadPubkey i 24 = byteArrayReadPubkey b 24 ∧
    byteArrayReadPubkey i 56 = byteArrayReadPubkey b 56 ∧
    byteArrayReadPubkey i 88 = byteArrayReadPubkey b 88 ∧
    byteArrayReadPubkey i 120 = a.key quote ∧ byteArrayReadPubkey b 120 = a.key quote ∧
    byteArrayReadU64 i 160 = byteArrayReadU64 b 160

open Begin in
/-- The realm signs and must be owned by this program. -/
def GenesisRealm : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64),
  (dao, {signer := true, owner := .program, minSize := 88, tag := some (0, 0x4C525647)}) ∈
    (handler sig slot).specs

open Begin in
/-- The same opening handler checks both owners and exact layouts. -/
def GenesisAuctionAccounts : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64),
  (rewardConfig, rewardSpec) ∈ (handler sig slot).specs ∧
  (market, marketSpec) ∈ (handler sig slot).specs

open Begin in
def GenesisIssue : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Issue),
  let coin := (a.acct mint).data
  let src := (a.acct vault).data
  let lp := (a.acct lpVault).data
  (handler sig slot).read.eval a = .ok v →
    byteArrayReadPubkey (a.acct dao).data 8 = a.key mint ∧
    0 < v.supply ∧ v.supply = byteArrayReadU64 coin 36 ∧
    byteArrayReadU64 src 64 = v.supply ∧ byteArrayReadU64 lp 64 = 0 ∧
    byteArrayReadPubkey src 0 = a.key mint ∧ byteArrayReadPubkey src 32 = a.key authority ∧
    byteArrayReadPubkey lp 0 = a.key mint ∧ byteArrayReadPubkey lp 32 = a.key lpAuthority ∧
    byteArrayReadPubkey coin 4 = a.key mintAuthority ∧
    v.mint = a.key mint ∧ v.vault = a.key vault ∧ v.lpVault = a.key lpVault ∧
    v.lpAuthority = a.key lpAuthority ∧ v.dao = a.key dao ∧
    v.insurance = a.key insurance ∧ v.buffer = a.key buffer ∧ linked.eval a = .ok () ∧
    feeSource.eval a = .ok () ∧ auction.eval a = .ok ()

open Begin in
/-- The issuance authority uses the distributor under Incentives.
    Spot custody uses the pool under the executing program. The deployed
    entry runs these gates. No tokens start as distributed. -/
def GenesisInitialBook : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Issue) (c : Calendar),
  let h := handler sig slot
  h.targets 0 = book ∧
  h.fields 0 v slot c = Book.set [.header sig.bump 0 0, .supply v.supply, .remaining v.supply,
    .principal 0, .voted 0, .start v.start, .depositEnd c.depositEnd, .voteEnd c.voteEnd,
    .triggerEnd c.triggerEnd, .claimSlots v.duration, .deadline 0, .dao v.dao, .mint v.mint,
    .vault v.vault, .quote v.quote, .insurance v.insurance, .buffer v.buffer,
    .insProgram v.insProgram, .pool v.pool, .lpVault v.lpVault, .lpAuthority v.lpAuthority,
    .distributor v.distributor, .mintAuthority v.mintAuthority, .incProgram v.incProgram] ∧
  mintPda = { tag := 0x6d636e69, seed1 := .account distributor,
              account := mintAuthority, prog := .account incProgram } ∧
  Spot.authorityOf pool lpAuthority =
    { tag := Spot.vaultTag, seed1 := .account pool, account := lpAuthority, err := Spot.bad }

open Register in
/-- One ballot address per book and owner, starting with zero voting power. -/
def GenesisBallot : Prop :=
  create.address =
    { tag := 0x4c414247, seed1 := .account book, seed2 := .account owner, account := ballot } ∧
  ∀ (pair : Pubkey × Pubkey) (slot : UInt64) (bump : UInt8),
    create.contents pair slot () bump = Ballot.set [.header, .book pair.1, .owner pair.2,
      .principal 0, .weight 0, .insurance 0, .buffer 0]

def GenesisOpenBounds : Prop := ∀ (sig : PdaSigner (Fin Begin.count)) (slot : UInt64),
  (Begin.handler sig slot).toUpdateN.Bounded ∧ (Begin.handler sig slot).toUpdateN.Safe ∧
  (Register.handler slot).toUpdateN.Bounded ∧ (Register.handler slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
