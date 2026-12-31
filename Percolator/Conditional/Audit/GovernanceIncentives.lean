import Percolator.Conditional.Audit.GovernanceBurn
import Percolator.Incentives.Audit.Veto

/-! # Cancellation through the deployed Incentives program

Use the SDK's Deployed assumption for the configured distributor.
A cancellation ran the actual Incentives entrypoint on the specified
accounts. With a preceding burn this uses the SPL frame assumption.
Config and weight records are read back from the
outer committed state. Closing a newly added target resizes the account,
so the target close and rent refund here describe the inner instruction.
-/
set_option autoImplicit false

namespace Percolator.Conditional.Audit.GovernanceIncentives
open LeanSVM LeanSVM.Verify
open Percolator.Conditional.Challenge.Finish Percolator.Conditional.Audit.GovernanceVeto
open Percolator.Conditional.Audit.GovernanceDelivery
open Percolator.Incentives

def Registered (d : Call) : Prop :=
  Deployed (d.key distributor) Percolator.Incentives.entry d.cpi d.linked

def Issued (d : Call) (s : Challenge.State) (r : Close.Result) : Prop :=
  Direct d s r ∨ (GovernanceBurn.Combined d s r ∧ GovernanceBurn.TokenFrame d s r)

def OnChain {op : UInt8} {n : Nat} (d : Call)
    (e : Attempt Percolator.Incentives.entry op n) : Prop :=
  e.pid = d.key distributor ∧ e.c.sysvars = d.c.sysvars ∧ e.ix.data.toList = [op] ∧
  e.metas = metasOf (sent d op) ∧ e.ok

def configAfter (d : Call) : IncentiveConfig :=
  IncentiveConfig.readBytes (d.committed.acctOrEmpty (d.key inc)).data

def RateCancelled (d : Call) : Prop :=
  ∃ e : VetoRate, OnChain d e ∧ e.Allowed ∧
    configAfter d = { e.cfg.before with
      pendingMintBps := 0, pendingMintActivateEpoch := 0, pendingMintPropId := 0 }

def WeightCancelled (d : Call) : Prop :=
  ∃ e : VetoWeight, OnChain d e ∧ e.Allowed ∧
    IncentiveTarget.readBytes (d.committed.acctOrEmpty (d.key watch)).data =
      { e.target.before with pendingWeight := 0, pendingActivateEpoch := 0, pendingPropId := 0 } ∧
    (configAfter d).weightReserve.toNat +
      reserved e.target.before.activeWeight e.target.before.pendingWeight e.target.before.pendingActivateEpoch =
      e.cfg.before.weightReserve.toNat + e.target.before.activeWeight.toNat

def AdditionCancelled (d : Call) : Prop :=
  ∃ e : VetoAdd, OnChain d e ∧ e.Allowed ∧ e.target.Closed ∧
    e.payer.new.lamports.toNat = e.payer.old.lamports.toNat + e.target.old.lamports.toNat ∧
    (configAfter d).targetCount.toNat + 1 = e.cfg.before.targetCount.toNat ∧
    (configAfter d).weightReserve.toNat +
      reserved e.target.before.activeWeight e.target.before.pendingWeight e.target.before.pendingActivateEpoch =
      e.cfg.before.weightReserve.toNat

def Cancelled (d : Call) (s : Challenge.State) : Prop :=
  (opcode s = 8 ∧ RateCancelled d) ∨
  (opcode s = 10 ∧ WeightCancelled d) ∨
  (opcode s = 11 ∧ AdditionCancelled d)

def Effect : Prop := ∀ (d : Call) (s : Challenge.State) (r : Close.Result),
  Issued d s r → Registered d → Cancelled d s

end Percolator.Conditional.Audit.GovernanceIncentives
