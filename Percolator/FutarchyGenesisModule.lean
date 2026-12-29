import Percolator.FutarchyTimedModule
import Percolator.Futarchy.Impl.GenesisOpen
import Percolator.Futarchy.Impl.GenesisVote
import Percolator.Futarchy.Impl.GenesisFunding
import Percolator.Futarchy.Impl.GenesisPayout
import Percolator.Futarchy.Impl.GenesisMarkets
import Percolator.Futarchy.Impl.Admission
import Percolator.Futarchy.Impl.GenesisEmissions
import Percolator.Futarchy.Impl.GenesisRewards
import Percolator.Futarchy.Impl.GenesisFees
import Percolator.Futarchy.Impl.Execution

/-! One program for Genesis, spot, bonded proposals and slot-based settlement.
    The unguarded pool initializer and launch are absent from this dispatch. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def install (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Install.count
    (fun i => Handler.entryPda (Spot.authorityOf Install.pool Install.authority)
      installHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def activate (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Launch.count
    (fun i => Handler.entry gatedHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

-- Resolve the additional addresses at the entry boundary. Neither
-- their seeds nor their program IDs come from instruction payloads.
def beginGenesis (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Begin.count
    (fun i => Handler.entryPda (authorityOf Begin.book Begin.authority)
      (fun sig slot => { Begin.handler sig slot with after := fun _ _ _ p => do
        let _ ← (Emissions.distributorOf Begin.book Begin.distributor).run p
        let _ ← Begin.mintPda.run p
        let _ ← (Spot.authorityOf Begin.pool Begin.lpAuthority).run p
        pure () }) Err.invalidArgument (input := i)) Err.invalidArgument input)

def submitPlan (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry planHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def allocate (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Genesis.Append.count
    (fun i => Handler.entry appendHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def registerBallot (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Register.count (fun i =>
    unroll_entry (Handler.createEntry Register.create Register.handler Err.invalidArgument i)) Err.invalidArgument input

def fund (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Funding.Deposit.count
    (fun i => Handler.entryPda (Funding.depositPda)
      Funding.depositHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def back (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cast.count
    (fun i => Handler.entry (voteHandler true) getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def retract (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cast.count
    (fun i => Handler.entry (voteHandler false) getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def elect (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Seal.count
    (fun i => Handler.entry sealHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def claimCoin (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Claim.count
    (fun i => Handler.entryPda (authorityOf Claim.book Claim.authority)
      claimHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def expire (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Expire.count
    (fun i => Handler.entryPda (authorityOf Expire.book Expire.authority)
      expireHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def lock (input : Ptr) : SolanaM Unit :=
  unroll_entry [Admission.specs, Admission.distinct] (CheckedDispatch.exactly Admission.Bond.count
    (fun i => Handler.entryPda (Admission.authorityOf Admission.Bond.ticket Admission.Bond.authority)
      Admission.lockHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def unlock (input : Ptr) : SolanaM Unit :=
  unroll_entry [Admission.specs, Admission.distinct] (CheckedDispatch.exactly Admission.Bond.count
    (fun i => Handler.entryPda (Admission.authorityOf Admission.Bond.ticket Admission.Bond.authority)
      Admission.releaseHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def request (input : Ptr) : SolanaM Unit :=
  unroll_entry [Funding.queueSpecs] (CheckedDispatch.exactly Funding.Request.count
    (fun i => Handler.entryPda (Funding.requestPda)
      Funding.requestHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def withdraw (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Funding.Withdraw.count
    (fun i => Handler.entryPda (Funding.withdrawPda)
      Funding.withdrawHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def forfeit (input : Ptr) : SolanaM Unit :=
  unroll_entry [Funding.queueSpecs] (CheckedDispatch.exactly Funding.Request.count
    (fun i => Handler.entryPda (Funding.requestPda)
      Funding.forfeitHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def cancelExit (input : Ptr) : SolanaM Unit :=
  unroll_entry [Funding.queueSpecs] (CheckedDispatch.exactly Funding.Request.count
    (fun i => Handler.entryPda (Funding.requestPda)
      Funding.cancelHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

-- Keep the permission query out of the five-CPI continuation so strict
-- replay has only four account cursors live across its flag checks.
@[inline] def emissionSlots (a b c d : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

@[noinline] def emissionPermissions (a b c d : AccountView) : SolanaM Unit :=
  let p := Query.Cursor.fixed (emissionSlots a b c d) ⟨0, 0⟩ 0
  unroll_handler [emissionSlots, Emissions.permissionSpecs]
    ((VerifiedHandler.checkSpecs (l := 0) Emissions.permissionSpecs).run p)

open Emissions.Activate in
def startEmissions (input : Ptr) : SolanaM Unit :=
  unroll_entry [Emissions.allocate, Emissions.assign, Emissions.initCpi, Emissions.addPool]
    (CheckedDispatch.exactly Emissions.Activate.count
    (fun i => Handler.entryPda Emissions.distributorCheck
      (fun sig slot => { Emissions.activate sig slot with after := fun v t u p => do
        emissionPermissions (p.slot payer) (p.slot distributor) (p.slot insuranceTarget) (p.slot bufferTarget)
        (Emissions.activate sig slot).after v t u p })
      Err.invalidArgument (input := i)) Err.invalidArgument input)

def fundLP (input : Ptr) : SolanaM Unit :=
  unroll_entry [Fees.destination, Fees.source] (CheckedDispatch.exactly Fees.Collect.count
    (fun i => Handler.entryPda Fees.authority Fees.collect
      Err.invalidArgument (input := i)) Err.invalidArgument input)

def checkpoint (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Rewards.Open.count
    (fun i => Handler.entryPda Rewards.openPda Rewards.openHandler
      Err.invalidArgument (input := i)) Err.invalidArgument input)

def submitScore (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Rewards.Submit.count
    (fun i => Handler.entryPda Rewards.submitPda Rewards.submitHandler
      Err.invalidArgument (input := i)) Err.invalidArgument input)

def collectReward (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Rewards.Claim.count
    (fun i => Handler.entryPda Rewards.claimPda Rewards.claimHandler
      Err.invalidArgument (input := i)) Err.invalidArgument input)

def applyRate (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.Rate.count
    (fun i => Handler.entry Execution.applyRate getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def applyWeight (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.Weight.count
    (fun i => Handler.entry Execution.applyWeight getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def addTarget (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.NewTarget.count
    (fun i => Handler.entry Execution.addTarget getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def revokeRate (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.UndoRate.count
    (fun i => Handler.entry Execution.revokeRate getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def revokeWeight (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.UndoWeight.count
    (fun i => Handler.entry Execution.revokeWeight getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def revokeTarget (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Execution.UndoAdd.count
    (fun i => Handler.entry Execution.revokeTarget getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(0, settle), (1, cancel), (2, Claims.create), (3, Claims.split), (4, Claims.merge), (5, Claims.redeem),
   (6, install), (7, Spot.sell), (8, Spot.buy), (9, Spot.collectBase), (10, Spot.collectQuote),
   (11, activate), (12, LP.release), (13, LP.redeemBase), (14, LP.redeemQuote), (15, Live.exchange),
   (16, Timed.configure), (17, Timed.issue), (18, Timed.observe), (19, Timed.sealDecision),
   (20, Timed.openRealm), (21, Timed.propose), (22, Live.emptyClaim),
   (23, beginGenesis), (24, submitPlan), (25, allocate), (26, registerBallot), (27, fund),
   (28, back), (29, retract), (30, elect), (31, claimCoin), (32, expire), (34, lock), (35, unlock),
   (36, request), (37, withdraw), (38, forfeit), (39, cancelExit), (40, startEmissions),
   (41, fundLP), (42, checkpoint), (43, submitScore), (44, collectReward),
   (45, applyRate), (46, applyWeight), (47, addTarget),
   (48, revokeRate), (49, revokeWeight), (50, revokeTarget)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Genesis
