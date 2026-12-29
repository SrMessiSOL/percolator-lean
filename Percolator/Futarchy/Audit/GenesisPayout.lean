import Percolator.Futarchy.Impl.GenesisPayout

/-! The two ways initial issuance can leave the vault, and their
    disjoint time windows. Neither path relies on the live mint supply. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis

def GenesisPayoutWindow : Prop := ∀ (n : Nat) (book vault mint authority : Fin n)
    (bump : UInt8) (a : Query.Inputs (Fin n)) (v : PayoutWindow),
  let b := Book.readBytes (a.acct book).data
  (payoutWindow book vault mint authority bump).eval a = .ok v →
    UInt64.ofNat a.ix.size = 1 ∧ b.phase = 1 ∧ b.bump = bump ∧
    b.mint = a.key mint ∧ b.vault = a.key vault ∧
    byteArrayReadPubkey (a.acct vault).data 0 = a.key mint ∧
    byteArrayReadPubkey (a.acct vault).data 32 = a.key authority ∧
    b.remaining ≤ byteArrayReadU64 (a.acct vault).data 64 ∧
    v.remaining = b.remaining ∧ v.deadline = b.deadline

open Claim in
/-- A claim can only debit an unspent entry from the winning plan.
    Only the original LP vault and its original owner may skip a signature. -/
def GenesisPayoutRecipient : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Award),
  let b := Book.readBytes (a.acct book).data
  let e := Entry.readBytes (a.acct entry).data
  let owner := byteArrayReadPubkey (a.acct dest).data 32
  (claimHandler sig slot).read.eval a = .ok v →
    (payoutWindow book vault mint authority sig.bump).eval a = .ok v.window ∧
    e.plan = b.winner ∧ e.claimed = 0 ∧ v.amount = e.amount ∧ v.lp = e.lp ∧
    byteArrayReadPubkey (a.acct dest).data 0 = a.key mint ∧ byteArrayRead (a.acct dest).data 108 = 1 ∧
    v.decimals = byteArrayRead (a.acct mint).data 44 ∧
    ((e.lp = 0 ∧ a.signer recipient = true ∧ e.recipient = a.key recipient ∧ owner = a.key recipient) ∨
     (e.lp = 1 ∧ e.recipient = a.key dest ∧ b.lpVault = a.key dest ∧ owner = b.lpAuthority))

open Claim in
/-- Any successful claim consumes exactly its own amount in integer atoms. -/
def GenesisPayoutAmount : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Award) (left : UInt64),
  ((claimHandler sig slot).compute v slot).eval = .ok left ↔
    slot < v.window.deadline ∧ 0 < v.amount ∧ left.toNat + v.amount.toNat = v.window.remaining.toNat

/-- Follow the remaining balance through any finite sequence of
    successful claim computations, including permissionless LP claims. -/
inductive GenesisClaims (initial : UInt64) : UInt64 → Nat → Prop
  | start : GenesisClaims initial initial 0
  | claim {v : Award} {paid : Nat} {sig : PdaSigner (Fin Claim.count)} {slot left : UInt64} :
      GenesisClaims initial v.window.remaining paid →
      ((claimHandler sig slot).compute v slot).eval = .ok left →
      GenesisClaims initial left (paid + v.amount.toNat)

def GenesisPayoutConservation : Prop := ∀ (initial left : UInt64) (paid : Nat),
  GenesisClaims initial left paid → paid + left.toNat = initial.toNat

open Claim in
def GenesisPayoutTransfer : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : Award) (left : UInt64) (p : Query.Cursor (Fin count)),
  let h := claimHandler sig slot
  h.targets 0 = book ∧ h.targets 1 = entry ∧
    h.fields 0 v slot left = Book.set [.remaining left] ∧
    h.fields 1 v slot left = Entry.set [.header v.lp 1 0] ∧
    h.after v slot left p = (do
      CPI.checkTokenProg (p.slot tokenProgram)
      CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot vault) (p.slot mint)
        (p.slot dest) (p.slot authority) v.amount v.decimals bookTag
        (AccountView.keyPtr (p.slot book)) sig.bump)

open Expire in
/-- Expiration closes claims and only burns the unpaid initial amount.
    It does not count extra tokens sent to the vault. -/
def GenesisPayoutBurn : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (v : PayoutWindow) (p : Query.Cursor (Fin count)),
  let h := expireHandler sig slot
  h.read = payoutWindow book vault mint authority sig.bump ∧
    ((h.compute v slot).eval = .ok () ↔ v.deadline ≤ slot) ∧
    h.targets 0 = book ∧ h.fields 0 v slot () = Book.set [.header sig.bump 2 0, .remaining 0] ∧
    h.after v slot () p =
      invokeBoundExt (.const splTokenProgId) 256 16 (p.slot tokenProgram)
        (.u8 8 (.u64 v.remaining .nil))
        (.cons vault true false <| .cons mint true false <| .cons authority false true .nil)
        (some (.checked sig)) p

def GenesisPayoutBounds : Prop := ∀ (sig : PdaSigner (Fin Claim.count))
    (other : PdaSigner (Fin Expire.count)) (slot : UInt64),
  (claimHandler sig slot).toUpdateN.Bounded ∧ (claimHandler sig slot).toUpdateN.Safe ∧
  (expireHandler other slot).toUpdateN.Bounded ∧ (expireHandler other slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
