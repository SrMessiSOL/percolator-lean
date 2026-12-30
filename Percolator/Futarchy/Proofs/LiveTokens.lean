import Percolator.Futarchy.Audit.LiveTokens
import LeanSVM.Verify.DslAuto

set_option autoImplicit false

namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open Percolator.Futarchy.Audit Percolator.Futarchy.Live Percolator.Futarchy.Live.Swap
open Percolator.Futarchy.Spot (Pool)
open Percolator.Futarchy.Claims (Vault)

private theorem routed (a : Inputs (Fin count)) (buy : Bool) :
    (branch buy (route true) (route false)).eval a = (route buy).eval a := by
  cases buy <;> rfl

theorem livePaymentRead : LivePaymentRead := by
  intro sig slot a v h
  svm_query_ok [swapHandler, Pool.q.bps, Pool.q.interval, Pool.q.lastSlot] at h
  obtain ⟨_, payment, _, _, rfl⟩ := h
  exact payment

theorem livePayment : LivePayment := by
  intro sig a v
  dsimp only
  intro h
  svm_query_ok [Swap.read, argByteAt, Pool.q.decision, Decision.q.outcome, Decision.q.endSlot] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨len, market, direction, active, key, pending, _, owner, hr, input, output,
    m, merged, rfl⟩ := h
  rw [routed] at hr
  exact ⟨len, active, of_decide_eq_true key, pending, of_decide_eq_true owner, rfl, market,
    direction, rfl, rfl, rfl, rfl, rfl, hr, input, output, merged, by simp [selectWord]⟩

theorem liveRoute : LiveRoute := by
  intro a buy
  dsimp only
  intro h
  cases buy <;> simp only [route, leg, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at h <;>
    svm_query_ok [Pool.q.quoteClaims, Pool.q.baseClaims, Pool.q.quoteVault, Pool.q.baseVault,
      Pool.q.quoteMint, Pool.q.baseMint, Pool.q.passCash, Pool.q.passCoin,
      Pool.q.failCash, Pool.q.failCoin] at h
  all_goals
    dsimp (config := { instances := true }) only [Query.Key.get] at h
    obtain ⟨⟨r, x, u, p, f⟩, ⟨s, y, v, q, g⟩⟩ := h
    exact ⟨⟨of_decide_eq_true r, of_decide_eq_true x, of_decide_eq_true u,
      of_decide_eq_true p, of_decide_eq_true f⟩, ⟨of_decide_eq_true s, of_decide_eq_true y,
      of_decide_eq_true v, of_decide_eq_true q, of_decide_eq_true g⟩⟩

theorem liveClaimAccounts : LiveClaimAccounts := by
  intro a r escrow yes no
  dsimp only
  intro h
  svm_query_ok [claims, Vault.q.decision, Vault.q.collateralVault, Vault.q.passMint, Vault.q.failMint] at h
  dsimp (config := { instances := true }) only [Query.Key.get] at h
  obtain ⟨d, v, p, f⟩ := h
  exact ⟨of_decide_eq_true d, of_decide_eq_true v, of_decide_eq_true p, of_decide_eq_true f⟩

private theorem increment (a b c : UInt64) (h : (Scalar.add a b).eval = .ok c) :
    c.toNat = a.toNat + b.toNat :=
  (checkedAdd_eval_ok_iff a b Err.arithmeticOverflow c).mp h |>.2.2

theorem liveFunding : LiveFunding := by
  constructor
  · intro market gross yes no merged h
    simp only [pairs, selectWord, Scalar.eval_ok_bind, Scalar.eval_ok_pure,
      decide_eq_true_eq] at h
    obtain ⟨y, hy, n, hn, rfl⟩ := h
    have ey := increment _ _ _ hy
    have en := increment _ _ _ hn
    simp only [apply_ite UInt64.toNat, UInt64.reduceToNat, beq_iff_eq] at ey en ⊢
    by_cases spot : market = 0
    · simp [spot]
    · simp only [spot, ↓reduceIte, ← ey, ← en]
      by_cases le : y ≤ n
      · rw [ite_eq_left le]
        exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
      · rw [ite_eq_right le]
        exact (Nat.min_eq_right (Nat.le_of_not_le fun g => le (UInt64.le_iff_toNat_le.mpr g))).symm
  · intro market out available
    by_cases spot : market = 0
    · simp [shortfall, spot]
    · by_cases less : available < out
      · simp [shortfall, spot, less, MathAuto.toNat_sub_eq
          (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp less))]
      · simp [shortfall, spot, less, Nat.sub_eq_zero_of_le
          (Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr less))]

theorem liveClaimCall : LiveClaimCall := by
  intro split sig slot amount p
  rfl

theorem liveZero : LiveZero := by
  intro slot a p
  dsimp only
  intro h
  svm_query_ok [emptyHandler] at h
  exact ⟨h.1, h.2, rfl, rfl⟩

theorem liveTransfers : LiveTransfers := by
  intro sig slot v t p
  refine ⟨.tail _ (.tail _ (.head _)), ?_⟩
  cases z : v.payment.market == 0 <;> cases y : v.payment.market == 1 <;>
    simp only [swapHandler, pay, receiveInput, payOutput, venue, z, y, Bool.false_eq_true,
      ↓reduceIte] <;> rfl

theorem liveExecution : LiveExecution := by
  intro sig slot v t
  dsimp only
  intro h
  simp only [swapHandler, Scalar.eval_ok_bind, Scalar.eval_ok_require, observed,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨_, deadline, _, fresh, priced⟩ := h
  exact ⟨deadline, fresh, priced, rfl, rfl⟩

theorem liveSwapBounds : LiveSwapBounds := by
  intro sig slot
  constructor
  · dsl_bounded swapHandler sig slot
  · dsl_safe swapHandler sig slot

end Percolator.Futarchy.Proofs
