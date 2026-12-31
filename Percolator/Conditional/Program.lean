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

open Percolator.Reward.Rec (Reward)

-- Ordinary and PDA entries unroll the entire exact-count check. Creation
-- unrolls only the inner handler. The row proofs pin both expansions.
local macro "checkedEntry " n:term:max run:term:max : term =>
  `(fun input => unroll_entry (CheckedDispatch.exactly $n (fun i => $run i) Err.invalidArgument input))
local macro "creationEntry " n:term:max run:term:max : term =>
  `(fun input => CheckedDispatch.exactly $n (fun i => unroll_entry ($run i)) Err.invalidArgument input)

open Percolator.Reward.Handlers in
def collect : Ptr → SolanaM Unit :=
  checkedEntry Start.count
    (Handler.entryPda (startAuthority.storedBump Start.config Reward.pdaBumpOff)
      Funding.collectHandler Err.invalidArgument)

def configure : Ptr → SolanaM Unit :=
  creationEntry Funding.Configure.count
    (Handler.createEntry Funding.createTerms Funding.configureHandler Err.invalidArgument)

open Percolator.GovernanceModule in
def openRealm : Ptr → SolanaM Unit :=
  checkedEntry OpenRealm.count (Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased)

open Percolator.GovernanceModule in
def propose : Ptr → SolanaM Unit :=
  checkedEntry Propose.count (Handler.entry proposeHandler getClockSlot GErr.aliased)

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

def openDecision : Ptr → SolanaM Unit :=
  checkedEntry Opening.Decision.count (Handler.entry Opening.decisionHandler getClockSlot Err.invalidArgument)

def openAddition : Ptr → SolanaM Unit :=
  checkedEntry Opening.Addition.count (Handler.entry Opening.additionHandler getClockSlot Err.invalidArgument)

section
def openPosition : Ptr → SolanaM Unit :=
  creationEntry Custody.Open.count
    (Handler.createEntry Custody.createPosition Custody.openHandler Err.invalidArgument)

open Custody.Move
local notation "moveGate" => rewardAuthority.storedBump config Reward.pdaBumpOff

def depositQuote : Ptr → SolanaM Unit :=
  checkedEntry count (Handler.entryPda moveGate putQuote Err.invalidArgument)

def depositCoin : Ptr → SolanaM Unit :=
  checkedEntry count (Handler.entryPda moveGate putCoin Err.invalidArgument)

def withdrawQuote : Ptr → SolanaM Unit :=
  checkedEntry count (Handler.entryPda moveGate takeQuote Err.invalidArgument)

def withdrawCoin : Ptr → SolanaM Unit :=
  checkedEntry count (Handler.entryPda moveGate takeCoin Err.invalidArgument)
end

set_option maxHeartbeats 1200000 in
def openBooks : Ptr → SolanaM Unit :=
  checkedEntry Batches.Open.count (Handler.entry Batches.openHandler getClockSlot Err.invalidArgument)

set_option maxHeartbeats 1200000 in
def sealBook : Ptr → SolanaM Unit :=
  checkedEntry Batches.Seal.count (Handler.entry Batches.sealHandler getClockSlot Err.invalidArgument)

set_option maxHeartbeats 1200000 in
def combineBooks : Ptr → SolanaM Unit :=
  checkedEntry Batches.Pair.count (Handler.entry Batches.combineHandler getClockSlot Err.invalidArgument)

def placeOrder : Ptr → SolanaM Unit :=
  checkedEntry Orders.Place.count (Handler.entry Orders.placeHandler getClockSlot Err.invalidArgument)

def postOrder : Ptr → SolanaM Unit :=
  checkedEntry Orders.Post.count (Handler.entry Orders.postHandler getClockSlot Err.invalidArgument)

def finishDecision : Ptr → SolanaM Unit :=
  checkedEntry Close.Finish.count
    (Handler.entryPda (Close.auth.storedBump Close.Finish.config Reward.pdaBumpOff)
      Close.handler Err.invalidArgument)

def openVeto : Ptr → SolanaM Unit :=
  checkedEntry Challenge.Start.count (Handler.entry Challenge.start getClockSlot Err.invalidArgument)

def finishVeto : Ptr → SolanaM Unit :=
  checkedEntry Challenge.Finish.count
    (Handler.entryPda (Challenge.auth.storedBump Challenge.Finish.config Reward.pdaBumpOff)
      Challenge.finish Err.invalidArgument)

def releaseVeto : Ptr → SolanaM Unit :=
  checkedEntry Challenge.Unused.count (Handler.entry Challenge.unusedHold getClockSlot Err.invalidArgument)

def releaseRemainder : Ptr → SolanaM Unit :=
  checkedEntry Challenge.Remainder.count (Handler.entry Challenge.childHold getClockSlot Err.invalidArgument)

def prepareBook : Ptr → SolanaM Unit :=
  creationEntry Preparation.Prepare.count
    (Handler.createEntry Preparation.createBook Preparation.bookHandler Err.invalidArgument)

def prepareTicket : Ptr → SolanaM Unit :=
  creationEntry Preparation.Prepare.count
    (Handler.createEntry Preparation.createTicket Preparation.ticketHandler Err.invalidArgument)

def cancelPreparation : Ptr → SolanaM Unit :=
  checkedEntry Preparation.Cancel.count
    (Handler.entry Preparation.cancelHandler getClockSlot Err.invalidArgument)

def closeTicket : Ptr → SolanaM Unit :=
  checkedEntry Cleanup.CloseTicket.count (Handler.entry Cleanup.closeTicket getClockSlot Err.invalidArgument)

def closeBook : Ptr → SolanaM Unit :=
  checkedEntry Cleanup.CloseBook.count (Handler.entry Cleanup.closeBook getClockSlot Err.invalidArgument)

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
