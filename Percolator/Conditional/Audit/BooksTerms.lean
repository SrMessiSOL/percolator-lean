import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseCreate
import LeanSVM.Verify.HandlerMeets
import Percolator.Conditional.Program

/-! # Op 8. Set the terms once per realm

The realm, Reward and the payer sign. Quote differs from the voting
token. The delay must leave one further epoch after a full voting period.
All arithmetic intermediates have to fit in the program's word size.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.BooksTerms
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule (GovRealm GOV_REALM_MAGIC)
open Percolator.Incentives (IncentiveConfig)
open Percolator.Reward.Rec (Reward)

svm_call Call accounts Funding.Configure entry Percolator.Conditional.dispatch opcode 8
  records terms : Terms, realm : GovRealm, config : Reward, inc : IncentiveConfig

variable (d : Call)

def distributorRecord : AccountSpec (Fin Funding.Configure.count) where
  owner := .account Funding.Configure.distributor
  minSize := IncentiveConfig.size
  exactSize := some IncentiveConfig.size
  tag := some (0, IncentiveConfig.marker)

def Call.Accounts : Prop :=
  d.terms.writable ∧ (d.payer.writable ∧ d.payer.signed) ∧
  (d.realm.signed ∧ IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC) ∧
  (d.config.signed ∧ IsRecord d.config.old d.pid Reward.size Reward.marker) ∧
  distributorRecord.Sat d.inputs Funding.Configure.inc

def Call.Links : Prop :=
  d.ix.size = 73 ∧ d.inc.before.govProgram = d.pid ∧ d.inc.before.govRealm = d.realm.key ∧
  d.inc.before.mint = d.realm.before.mint ∧ d.config.before.targetMint = d.realm.before.mint ∧
  d.config.before.quoteMint ≠ d.realm.before.mint

def Call.params : Funding.View :=
  ⟨d.realm.key, d.config.key, d.inc.key, d.distributor.key, d.realm.before.votingPeriodSlots,
    d.inc.before.epochLenSlots, d.inc.before.activationDelayEpochs,
    byteArrayReadU64 d.ix 1, byteArrayReadU64 d.ix 9, byteArrayReadU64 d.ix 17,
    byteArrayReadU64 d.ix 25, byteArrayReadU64 d.ix 33, byteArrayReadU64 d.ix 41,
    byteArrayReadU64 d.ix 49, byteArrayReadU64 d.ix 57, byteArrayReadU64 d.ix 65⟩

def Valid (v : Funding.View) (batches : UInt64) : Prop :=
  let n := v.period / v.interval
  (((0 < v.interval ∧ 0 < v.low) ∧ 0 < v.step) ∧ 0 < v.lot) ∧
  ((0 < v.depth ∧ 0 < v.feeRate) ∧ v.exception ≤ 1) ∧ (0 < v.epoch ∧ 0 < v.delay) ∧
  ∃ span : UInt64, span.toNat = v.step.toNat * 7 ∧
  ∃ high : UInt64, high.toNat = v.low.toNat + span.toNat ∧
  ∃ margin : UInt64, margin.toNat = v.period.toNat + v.epoch.toNat ∧
  ∃ available : UInt64, available.toNat = (v.delay - 1).toNat * v.epoch.toNat ∧
  margin ≤ available ∧ (0 < n ∧ n * v.interval = v.period) ∧ (0 < v.pot ∧ 0 < v.veto) ∧
  ∃ total : UInt64, total.toNat = v.pot.toNat + v.veto.toNat ∧
  ∃ both : UInt64, both.toNat = total.toNat * n.toNat ∧ n = batches

def chosen (v : Funding.View) (n : UInt64) : Terms :=
  { realm := v.dao, reward := v.reward, incentives := v.incentive, incProgram := v.distributorKey,
    period := v.period, interval := v.interval, batches := n, low := v.low, step := v.step,
    lot := v.lot, depth := v.depth, feeRate := v.feeRate, proposalPot := v.pot, vetoPot := v.veto,
    exception := v.exception, epoch := v.epoch, delay := v.delay }

def Call.seeds := u32ToLeBytes 0x4d525442 ++ pubkeyToBytes d.realm.key

structure Call.Allowed : Prop where
  count : d.metas.length = 7
  distinct : d.Distinct
  system : d.system.key = systemProgId
  auth : d.Accounts
  linked : d.Links
  valid : ∃ batches, Valid d.params batches
  canonical : AtCanonical d.seeds d.pid d.terms.key
  unused : Unused d.terms

def OnlyIf : Prop := Call.ExactlyThisManyAccounts ∧ ∀ d : Call, d.ok → d.Allowed
def Works : Prop := ∀ d : Call, d.Allowed → CanPay d.payer (missing d.c.rent d.terms Terms.size) →
  UsualRent d.c.rent → d.terms.old.executable = false → d.payer.old.executable = false → d.ok
def Effect : Prop := ∀ d : Call, d.ok →
  New d.c.rent d.pid Terms.size d.terms ∧ Paid d.payer (missing d.c.rent d.terms Terms.size) ∧
  (∀ call ∈ d.calls, call.programIs systemProgId) ∧ d.OnlyChanges [d.payer.key, d.terms.key] ∧
  byteArrayReadU32 d.terms.new.data 0 = Terms.marker ∧
  ∃ n, Valid d.params n ∧ d.terms.after = chosen d.params n

def Promises : Prop := OnlyIf ∧ Works ∧ Effect

end Percolator.Conditional.Audit.BooksTerms
