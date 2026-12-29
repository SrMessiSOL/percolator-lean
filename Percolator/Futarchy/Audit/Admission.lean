import Percolator.Futarchy.Impl.Admission

/-! Sponsors escrow a fixed amount under a ticket bound to one decision.
    These promises cover the reads, exact accounting, writes and SPL calls
    of the handlers that own both the receipt and the admission total. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Futarchy.Admission Percolator.Futarchy.Admission.Bond
open Percolator.Futarchy.Spot (Pool)
open Percolator.Incentives (GovProposal)

/-- The proposal, pool, decision, COIN mint and PDA vault agree. -/
def AdmissionBinding : Prop := ∀ (l : Nat) (a : Query.Inputs (Fin count)) (v : Admission.State),
  let d := Decision.readBytes (a.acct decision).data
  let g := GovProposal.readBytes (a.acct proposal).data
  let s := Pool.readBytes (a.acct pool).data
  (binding (l := l)).eval a = .ok v →
    d.proposal = a.key proposal ∧ d.pool = a.key pool ∧ d.realm = g.realm ∧ d.realm = s.dao ∧
    d.proposalId = g.proposalId ∧ d.endSlot = g.votingEndSlot ∧ s.baseMint = a.key mint ∧
    byteArrayReadPubkey (a.acct vault).data 0 = a.key mint ∧
    byteArrayReadPubkey (a.acct vault).data 32 = a.key authority ∧
    byteArrayReadPubkey (a.acct coins).data 0 = a.key mint ∧
    byteArrayReadPubkey (a.acct coins).data 32 = a.key owner ∧
    v = ⟨d.lockedCoin, d.endSlot, d.outcome, s.active, decide (s.decision = a.key decision),
      byteArrayRead (a.acct mint).data 44⟩

/-- An unused ticket signs on deposit. The amount comes from the instruction. -/
def AdmissionDeposit : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Deposit),
  let g := GovProposal.readBytes (a.acct proposal).data
  let h := lockHandler sig slot
  h.read.eval a = .ok v →
    UInt64.ofNat a.ix.size = 9 ∧ g.passed = 0 ∧ g.pad = 0 ∧
    (ticket, {signer := true, writable := true, owner := .program, tag := some (0, 0),
              minSize := Ticket.size, exactSize := some Ticket.size}) ∈ h.specs ∧
    (binding (l := 9)).eval a = .ok v.state ∧
    v = ⟨v.state, byteArrayReadU64 a.ix 1, a.key decision, a.key owner, a.key mint, a.key vault⟩

/-- The caller cannot name a different decision, owner, vault or refund amount. -/
def AdmissionRefund : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64)
    (a : Query.Inputs (Fin count)) (v : Refund),
  let r := Ticket.readBytes (a.acct ticket).data
  (releaseHandler sig slot).read.eval a = .ok v →
    UInt64.ofNat a.ix.size = 1 ∧ r.decision = a.key decision ∧ r.owner = a.key owner ∧
    r.mint = a.key mint ∧ r.vault = a.key vault ∧ r.bump = sig.bump ∧
    (binding (l := 1)).eval a = .ok v.state ∧ v.amount = r.quantity ∧ v.bump = sig.bump

/-- Only a positive contribution before launch and before expiry can be counted.
    Every accepted atom increases the decision's aggregate by one. -/
def AdmissionCredit : Prop := ∀ (sig : PdaSigner (Fin count)) (slot total : UInt64) (v : Deposit),
  let s := v.state
  ((lockHandler sig slot).compute v slot).eval = .ok total ↔
    slot < s.deadline ∧ s.outcome = 0 ∧ ¬(s.active ≠ 0 ∧ s.attached = true) ∧
    0 < v.amount ∧ total.toNat = s.total.toNat + v.amount.toNat

/-- A ticket can be retracted until activation. Once active only PASS or FAIL
    allows redemption, even when the deadline has passed. Zero is never paid twice. -/
def AdmissionDebit : Prop := ∀ (sig : PdaSigner (Fin count)) (slot total : UInt64) (v : Refund),
  let s := v.state
  ((releaseHandler sig slot).compute v slot).eval = .ok total ↔
    s.outcome ≤ 2 ∧ (s.active ≠ 0 → s.attached = true → s.outcome ≠ 0) ∧
    0 < v.amount ∧ total.toNat + v.amount.toNat = s.total.toNat

/-- Deposit and refund both require the sponsor. Only the ticket and the
    decision's locked amount change. The spent ticket keeps its marker. -/
def AdmissionWrites : Prop := ∀ (sig : PdaSigner (Fin count)) (slot total : UInt64)
    (v : Deposit) (u : Refund) (p : Query.Cursor (Fin count)),
  let h := lockHandler sig slot
  let r := releaseHandler sig slot
  (owner, {signer := true}) ∈ h.specs ∧ (owner, {signer := true}) ∈ r.specs ∧
  h.targets 0 = ticket ∧ h.targets 1 = decision ∧ r.targets 0 = ticket ∧ r.targets 1 = decision ∧
  h.fields 0 v slot total = Ticket.init
    { bump := sig.bump, status := 0, reserved := 0, quantity := v.amount
      decision := v.market, owner := v.sponsor, mint := v.coin, vault := v.escrow } ∧
  r.fields 0 u slot total = Ticket.set [.quantity 0] ∧
  h.fields 1 v slot total = Decision.set [.lockedCoin total] ∧
  r.fields 1 u slot total = Decision.set [.lockedCoin total] ∧
  h.after v slot total p = (do
    CPI.checkTokenProg (p.slot tokenProgram)
    CPI.tokenTransferChecked (p.slot tokenProgram) (p.slot coins) (p.slot mint)
      (p.slot vault) (p.slot owner) v.amount v.state.decimals) ∧
  r.after u slot total p = (do
    CPI.checkTokenProg (p.slot tokenProgram)
    CPI.tokenTransferCheckedSigned (p.slot tokenProgram) (p.slot vault) (p.slot mint)
      (p.slot coins) (p.slot authority) u.amount u.state.decimals vaultTag
      (AccountView.keyPtr (p.slot ticket)) u.bump)

def AdmissionBounds : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64),
  (lockHandler sig slot).toUpdateN.Bounded ∧ (lockHandler sig slot).toUpdateN.Safe ∧
  (releaseHandler sig slot).toUpdateN.Bounded ∧ (releaseHandler sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
