import Percolator.FutarchyModule

/-!
# What settlement promises

These sentences concern the declared handlers' reads, computation and writes. They say nothing about
how a market obtains its prices. A producer must cover the same window on both sides and
remember any interruption of liquidity. Each TWAP is a pair of 64-bit words.
-/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify Percolator.Incentives

/-- The only possible input to the comparison comes from a matching market and an open
    proposal. The caller cannot supply a price or choose a different cutoff. -/
def MarketBinding : Prop := ∀ (slot : UInt64) (x : Query.Inputs (Fin Settle.count)) (v : ResultInput),
  let p := GovProposal.readBytes (x.acct Settle.proposal).data
  let m := Decision.readBytes (x.acct Settle.market).data
  (settleHandler slot).read.eval x = .ok v ↔
    UInt64.ofNat x.ix.size = 1 ∧ (x.acct Settle.proposal).lamports ≠ 0 ∧ (x.acct Settle.market).lamports ≠ 0 ∧
    p.passed = 0 ∧ p.pad = 0 ∧ m.outcome = 0 ∧ byteArrayReadU64 (x.acct Settle.market).data 0 >>> 48 = 0 ∧
    m.proposal = x.key Settle.proposal ∧ m.realm = p.realm ∧ m.proposalId = p.proposalId ∧
    0 < p.votingEndSlot ∧ m.endSlot = p.votingEndSlot ∧ m.coveredThrough = p.votingEndSlot ∧
    p.actionKind ≤ 3 ∧ m.liquidityGap ≤ 1 ∧
    ⟨p.actionKind, p.targetKind, p.proposalId, p.votingEndSlot,
      m.passHigh, m.passLow, m.failHigh, m.failLow, m.liquidityGap⟩ = v

/-- Only a passed veto may cancel a passed non-veto of its own realm. Both the account key
    and the proposal number must match the decision made by the veto market. -/
def VetoBinding : Prop := ∀ (slot : UInt64) (x : Query.Inputs (Fin Cancel.count)) (v : VetoInput),
  let a := GovProposal.readBytes (x.acct Cancel.veto).data
  let b := GovProposal.readBytes (x.acct Cancel.target).data
  (cancelHandler slot).read.eval x = .ok v ↔
    UInt64.ofNat x.ix.size = 1 ∧ (x.acct Cancel.veto).lamports ≠ 0 ∧ (x.acct Cancel.target).lamports ≠ 0 ∧
    a.passed = 1 ∧ a.pad = 0 ∧ a.actionKind = 3 ∧ b.passed = 1 ∧ b.pad = 0 ∧ b.actionKind < 3 ∧
    a.realm = b.realm ∧ a.targetKey = x.key Cancel.target ∧ a.newValue = b.proposalId ∧
    ⟨b.actionKind, b.targetKind, b.proposalId, a.proposalId⟩ = v

/-- Settlement refuses to decide early. At or after the deadline, PASS requires uninterrupted
    liquidity and a strictly greater average over the common window. A zero side or tie fails. -/
def MarketDecides : Prop := ∀ (v : ResultInput) (slot : UInt64) (won : Bool),
  let passPrice := v.passHigh.toNat * 2^64 + v.passLow.toNat
  let failPrice := v.failHigh.toNat * 2^64 + v.failLow.toNat
  ((settleHandler slot).compute v slot).eval = .ok won ↔
    v.endSlot ≤ slot ∧
    (won = true ↔ v.gap = 0 ∧ 0 < failPrice ∧ failPrice < passPrice)

/-- Only two headers are written. PASS enables execution. FAIL closes the proposal without
    enabling execution. Byte 7 distinguishes a terminal loss from an open proposal. -/
def DecisionWrites : Prop := ∀ (v : ResultInput) (slot : UInt64) (won : Bool),
  let h := settleHandler slot
  h.targets 0 = Settle.proposal ∧ h.targets 1 = Settle.market ∧
  h.fields 0 v slot won = GovProposal.set
    [.word0 PROPOSAL (if won then 1 else 0) v.kind v.targetKind (if won then 0 else 1)] ∧
  h.fields 1 v slot won = Decision.set [.header (if won then 1 else 2) v.gap 0]

/-- The only written account is the target. Its header changes to the vetoed state.
    The veto itself is read-only. -/
def VetoWrites : Prop := ∀ (v : VetoInput) (slot : UInt64),
  let h := cancelHandler slot
  h.targets 0 = Cancel.target ∧
  h.fields 0 v slot () = GovProposal.set [.word0 PROPOSAL 2 v.kind v.targetKind 0]

/-- Both handlers' declared checks read inside their inputs. Their writes fit the distinct,
    writable program accounts. -/
def AccountBounds : Prop := ∀ slot : UInt64,
  (settleHandler slot).toUpdateN.Bounded ∧ (settleHandler slot).toUpdateN.Safe ∧
  (cancelHandler slot).toUpdateN.Bounded ∧ (cancelHandler slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
