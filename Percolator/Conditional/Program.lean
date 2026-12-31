import LeanSVM.Verify.DispatchRows
import Percolator.RewardModule
import Percolator.Conditional.Impl.Custody
import Percolator.Conditional.Impl.Cleanup
import Percolator.Conditional.Impl.Orders
import Percolator.Conditional.Impl.Veto

/-! Conditional Reward entry. The first five instructions reuse Reward's
    entries and accounts. All conditional handlers are declared in Impl.
    The two external PDA checks below run in the handler's after step. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Percolator.Conditional
open LeanSVM LeanSVM.Input LeanSVM.Verify
open LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPdaExt

open Percolator.Reward.Handlers in
def collect (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Start.count
    (fun i => Handler.entryPda (startAuthority.storedBump Start.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Funding.collectHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def configure (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Funding.Configure.count (fun i =>
    unroll_entry (Handler.createEntry Funding.createTerms Funding.configureHandler Err.invalidArgument i))
    Err.invalidArgument input

open Percolator.GovernanceModule in
def openRealm (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenRealm.count
    (fun i => Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased (input := i))
    Err.invalidArgument input)

open Percolator.GovernanceModule in
def propose (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry proposeHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

namespace Opening

/- Verify the external address atomically after the writes.
   Neither check creates a signer for the distributor. -/
open Decision in
@[inline] def decisionHandler (now : UInt64) : Handler 3 (Fin count) 1 View Plan :=
  let base := decisionBase now
  { base with after := fun _ _ _ p => do
      let _ ← appliedAddress.run p
      pure () }

open Addition in
@[inline] def additionHandler (now : UInt64) : Handler 3 (Fin count) 1 View Plan :=
  let base := additionBase now
  { base with after := fun _ _ _ p => do
      let _ ← address.run p
      pure () }

end Opening

def openDecision (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Opening.Decision.count
    (fun i => Handler.entry Opening.decisionHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def openAddition (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Opening.Addition.count
    (fun i => Handler.entry Opening.additionHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

section
def openPosition (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Custody.Open.count (fun i =>
    unroll_entry (Handler.createEntry Custody.createPosition Custody.openHandler Err.invalidArgument i))
    Err.invalidArgument input

open Custody.Move

def depositQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      putQuote Err.invalidArgument (input := i)) Err.invalidArgument input)

def depositCoin (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      putCoin Err.invalidArgument (input := i)) Err.invalidArgument input)

def withdrawQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      takeQuote Err.invalidArgument (input := i)) Err.invalidArgument input)

def withdrawCoin (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly count
    (fun i => Handler.entryPda (rewardAuthority.storedBump config Percolator.Reward.Rec.Reward.pdaBumpOff)
      takeCoin Err.invalidArgument (input := i)) Err.invalidArgument input)
end

set_option maxHeartbeats 1200000 in
def openBooks (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Open.count
    (fun i => Handler.entry Batches.openHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

set_option maxHeartbeats 1200000 in
def sealBook (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Seal.count
    (fun i => Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

set_option maxHeartbeats 1200000 in
def combineBooks (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Batches.Pair.count
    (fun i => Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def placeOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Orders.Place.count
    (fun i => Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def postOrder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Orders.Post.count
    (fun i => Handler.entry Orders.postHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def finishDecision (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Close.Finish.count
    (fun i => Handler.entryPda (Close.auth.storedBump Close.Finish.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Close.handler Err.invalidArgument (input := i)) Err.invalidArgument input)

def openVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Start.count
    (fun i => Handler.entry Challenge.start getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def finishVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Finish.count
    (fun i => Handler.entryPda
      (Challenge.auth.storedBump Challenge.Finish.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Challenge.finish Err.invalidArgument (input := i)) Err.invalidArgument input)

def releaseVeto (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Unused.count
    (fun i => Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def releaseRemainder (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Challenge.Remainder.count
    (fun i => Handler.entry Challenge.childHold getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def prepareBook (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Preparation.Prepare.count (fun i =>
    unroll_entry (Handler.createEntry Preparation.createBook Preparation.bookHandler Err.invalidArgument i))
    Err.invalidArgument input

def prepareTicket (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Preparation.Prepare.count (fun i =>
    unroll_entry (Handler.createEntry Preparation.createTicket Preparation.ticketHandler Err.invalidArgument i))
    Err.invalidArgument input

def cancelPreparation (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Preparation.Cancel.count
    (fun i => Handler.entry Preparation.cancelHandler getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def closeTicket (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cleanup.CloseTicket.count
    (fun i => Handler.entry Cleanup.closeTicket getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

def closeBook (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cleanup.CloseBook.count
    (fun i => Handler.entry Cleanup.closeBook getClockSlot Err.invalidArgument (input := i))
    Err.invalidArgument input)

open Percolator.Reward.Handlers in
def rows : CheckedDispatch.OpcodeRows :=
  [(0, handleInitReward), (1, startEpochEntry), (2, handleSubmitBid),
   (3, settleEpochEntry), (4, claimQuoteEntry), (5, collect), (6, openRealm),
   (7, propose), (8, configure), (9, openDecision),
   (10, openPosition), (11, depositQuote), (12, depositCoin), (13, withdrawQuote),
   (14, withdrawCoin), (15, openBooks), (16, placeOrder), (17, sealBook),
   (18, combineBooks), (19, finishDecision), (20, postOrder), (21, openVeto), (22, finishVeto),
   (23, releaseVeto), (24, openAddition), (25, releaseRemainder),
   (26, prepareBook), (27, prepareTicket), (28, cancelPreparation), (29, closeTicket), (30, closeBook)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Conditional
