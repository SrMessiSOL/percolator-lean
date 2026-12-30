import Percolator.Futarchy.Impl.Shortfall
import Percolator.Futarchy.Audit.FeeAuction

/-! Connect the executable retirement, opening and settlement calculations to
    accounting in atoms. Calls are specified at the handler boundary. The SPL
    runtime and the translation to sBPF have separate obligations. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Seed.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator Percolator.Reward Percolator.Reward.Handlers
open Shortfall Start

/-- Exact success criterion of the checked u64 code. The inequality is
    strict. Neither deposits outside the accounting nor pending receipts
    enlarge capacity. The vault must cover both the release and all claims. -/
def ShortfallCompute : Prop := ∀ (sig : PdaSigner (Fin 10)) (slot : UInt64)
    (a : State) (released : UInt64),
  ((handler sig slot).compute a slot).eval = .ok released ↔
    a.terminal = true ∧ a.carry.toNat + a.finalFees.toNat < 2 ^ 64 ∧
    a.matched.toNat + (a.carry.toNat + a.finalFees.toNat) / 2 < a.goal.toNat ∧
    released.toNat = a.carry.toNat + a.matched.toNat ∧
    released.toNat + a.pending.toNat ≤ a.balance.toNat

def beforeRetirement (a : State) (burned : Nat) : Book :=
  ⟨a.carry.toNat, a.pending.toNat, a.matched.toNat, a.coins.toNat, burned⟩

/-- The release agrees with the natural-number transition for any previous
    burn history. Final fees remain in Core until the next opening. -/
def ShortfallRefinement : Prop := ∀ (sig : PdaSigner (Fin 10)) (slot : UInt64)
    (a : State) (released : UInt64) (burned : Nat),
  ((handler sig slot).compute a slot).eval = .ok released ↔
    a.carry.toNat + a.finalFees.toNat < 2 ^ 64 ∧
    released.toNat + a.pending.toNat ≤ a.balance.toNat ∧
    abandon a.goal.toNat (beforeRetirement a burned) a.terminal true a.finalFees.toNat =
      some (0, ⟨released.toNat, a.pending.toNat, 0, 0, burned + a.coins.toNat⟩)

/-- The only two writes target the bound config and pool. The only CPI
    burns the recorded amount from escrow with the Reward signer. -/
def ShortfallOutputs : Prop := ∀ (sig : PdaSigner (Fin 10)) (slot released : UInt64)
    (a : State) (p : Query.Cursor (Fin 10)),
  let h := handler sig slot
  h.targets 0 = config ∧ h.targets 1 = pool ∧
  h.fields 0 a slot released =
    (.put 0 (a.head ||| 0x1000000000000) <| .put matchedOff 0 <| .put coinOff 0 <|
      .put Rec.Reward.rolloverOff released .nil) ∧
  h.fields 1 a slot released = .put 0 voidMarker .nil ∧
  h.after a slot released p =
    (if a.coins != 0 then
      invokeBoundExt (.account token) 256 16 (p.slot token) (.u8 8 (.u64 a.coins .nil))
        (.cons escrow true false <| .cons mint true false <| .cons authority false true .nil)
        (some (.checked sig)) p
     else pure ())

/-- Activating a pool requires the full quote target and enough vault
    balances to protect the live auction, carry and every outstanding claim. -/
def ActivationCovered : Prop := ∀ (sig : PdaSigner (Fin Activate.count)) (slot : UInt64)
    (a : Funding),
  ((activateHandler sig slot).compute a slot).eval = .ok () ↔
    0 < a.goal ∧ a.goal ≤ a.matched ∧ 0 < a.coins ∧ a.coins ≤ a.baseBalance ∧
    a.matched.toNat + a.pending.toNat + a.active.toNat + a.rollover.toNat ≤ a.quoteBalance.toNat

/-- The opening charges the pot once. In funding mode a successful
    opening respects the terminal ceiling. In burn mode Reward sees the
    entire available amount and the original minimum for its dust rules. -/
def ShortfallOpening : Prop := ∀ (a : StartRead) (slot goal matched : UInt64)
    (mode : UInt8) (done : Bool) (b : StartPlan),
  (roundPlan ⟨a, done, effectiveGoal goal mode, matched⟩ slot).eval = .ok b →
    b.pot.toNat + b.rest.toNat = a.rollover.toNat + a.claim.toNat ∧
    (mode = 0 → done = true → goal.toNat ≤ matched.toNat + (a.rollover.toNat + a.claim.toNat) / 2) ∧
    (mode ≠ 0 → ∃ r,
      (startPlan { a with rollover := 0, claim := a.rollover + a.claim } slot).eval = .ok r ∧
      b = { r with rest := b.rest })

/-- A retired pool leaves the original Reward settlement and its burn
    invocation unchanged, with both LP counters staying at zero. -/
def ShortfallSettlement : Prop := ∀ (sig : PdaSigner (Fin 6)) (slot goal : UInt64)
    (mode : UInt8) (a : SettleRead) (b : SettlePlan) (p : Query.Cursor (Fin 6)),
  let v : Closing := ⟨a, effectiveGoal goal mode, 0, 0⟩
  mode ≠ 0 →
    (((awardHandler sig slot).compute v slot).eval = .ok ⟨b, 0, 0⟩ ↔
      (settlePlan a slot).eval = .ok b) ∧
    (awardHandler sig slot).after v slot ⟨b, 0, 0⟩ p =
      (settleEpoch sig slot).after a slot b p

end Percolator.Futarchy.Seed.Audit
