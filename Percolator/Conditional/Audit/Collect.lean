import Percolator.Conditional.Program
import LeanSVM.Verify.HandlerMeets

/-! # Collect fees without opening an ordinary auction (5)

The same ten accounts as Reward's StartEpoch. Nobody can redirect a
claim, collect from the next market at a reused address or collect while
a pot is active. The only credit is to the free rollover. As in Reward,
actual delivery of quote relies on the named Core honouring ClaimReward.
-/
set_option autoImplicit false
namespace Percolator.Conditional.Audit.Collect
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open Percolator.Reward.Handlers

abbrev Call := Attempt Percolator.Conditional.dispatch 5 10
abbrev gate := startAuthority.storedBump Start.config Percolator.Reward.Rec.Reward.pdaBumpOff

def Allowed (d : Call) : Prop :=
  d.metas.length = 10 ∧ d.Distinct ∧ gate.matchesPda d.inputs = true ∧
  (∀ p ∈ (Funding.collectHandler (gate.signer d.inputs) d.c.slot).specs, p.2.Sat d.inputs p.1) ∧
  d.ix.size = 1 ∧ ∃ v, startRead.eval d.inputs = .ok v ∧ 0 < v.claim ∧
    v.rollover.toNat + v.claim.toNat < 2^64

/-- Program checks, availability of the signer and acceptance by the configured Core. -/
def Ready (d : Call) : Prop :=
  gate.bounded d.inputs ∧ claimCall.target.fits d.inputs ∧
  ∀ v r, startRead.eval d.inputs = .ok v →
    ((Funding.collectHandler (gate.signer d.inputs) d.c.slot).compute v d.c.slot).eval = .ok r →
    Handler.CanCall d.inputs (gate.key.get d.inputs :: d.sg) (claimCall.target.eval d.inputs)
      claimCall v d.c.slot r ∧
    d.CalleeAccepts (Funding.collectHandler (gate.signer d.inputs) d.c.slot) claimCall v r

def OnlyIf : Prop := Attempt.Exactly Percolator.Conditional.dispatch 5 10 ∧
  ∀ d : Call, d.ok → Allowed d

def Works : Prop := ∀ d : Call, Allowed d → Ready d → d.ok

/-- Claim the entire accrued reward, leave the active pot alone, and add exactly that
    claim to free quote. The protected accounts passed to Core are listed by claimCall. -/
def Effect : Prop := ∀ d : Call, d.ok → ∃ (v : StartRead) (r : StartPlan),
  startRead.eval d.inputs = .ok v ∧ 0 < v.claim ∧
  v.claim = byteArrayReadU64 (d.inputs.acct Start.market).data Percolator.Rec.Market.rewardAccruedOff.toNat ∧
  byteArrayReadU64 (d.inputs.acct Start.config).data Percolator.Reward.Rec.Reward.activeQuoteOff.toNat = 0 ∧
  r.rest.toNat = v.rollover.toNat + v.claim.toNat ∧
  d.CallMade { (Funding.collectHandler (gate.signer d.inputs) d.c.slot).toVerifiedHandlerN with }
    claimCall (fun _ _ _ => true) v r ∧
  WroteBut d.c d.committed d.pid [(d.key Start.config, [(Percolator.Reward.Rec.Reward.rolloverOff, r.rest)])]
    (Handler.passedTo d.inputs (some claimCall) v d.c.slot r)

end Percolator.Conditional.Audit.Collect
