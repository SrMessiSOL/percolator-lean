import Percolator.FutarchyLiveModule
import Percolator.Futarchy.Impl.Observe
import Percolator.Governance.Impl.OpenRealm
import Percolator.Governance.Impl.Propose

/-! One entry for the DAO's spot, conditional markets and slot-based settlement. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Timed
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def configure (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Configure.count
    (fun i => Handler.entry configureHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def issue (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly Issue.count (fun i =>
    unroll_entry (Handler.createEntry createDecision issueHandler Err.invalidArgument i)) Err.invalidArgument input

def start (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly LP.Launch.count
    (fun i => Handler.entry startHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def observe (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Observe.count
    (fun i => Handler.entry sampleHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def sealDecision (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Observe.count
    (fun i => Handler.entry sealHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

-- Reuse Toly's actual realm, numbering, mint snapshot and voting deadline.
-- Only the decision market can write a winning result.
open Percolator.GovernanceModule in
def openRealm (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly OpenRealm.count
    (fun i => Handler.entryPda OpenRealm.vaultAuthority OpenRealm.handler GErr.aliased (input := i))
    Err.invalidArgument input)

open Percolator.GovernanceModule in
def propose (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Propose.count
    (fun i => Handler.entry proposeHandler getClockSlot GErr.aliased (input := i)) Err.invalidArgument input)

def rows : CheckedDispatch.OpcodeRows :=
  [(0, settle), (1, cancel), (2, Claims.create), (3, Claims.split), (4, Claims.merge), (5, Claims.redeem),
   (6, Spot.initializePool), (7, Spot.sell), (8, Spot.buy), (9, Spot.collectBase), (10, Spot.collectQuote),
   (11, start), (12, LP.release), (13, LP.redeemBase), (14, LP.redeemQuote), (15, Live.exchange),
   (16, configure), (17, issue), (18, observe), (19, sealDecision), (20, openRealm), (21, propose),
   (22, Live.emptyClaim)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Timed
