import LeanSVM.Verify.DispatchRows
import Percolator.Futarchy.Impl.Shortfall
import Percolator.Futarchy.Impl.Resolve
import Percolator.Futarchy.Impl.ClaimTrade
import Percolator.Futarchy.Impl.SpotTrade
import Percolator.Futarchy.Impl.LPRedeem
import Percolator.Futarchy.Impl.Live
import Percolator.Futarchy.Impl.Observe
import Percolator.Governance.Impl.OpenRealm
import Percolator.Governance.Impl.Propose

/-! Decision markets for the Incentives governance interface.
    Timed.dispatch is the sole program entry. It reuses the original realm
    and proposal handlers and replaces coin voting with market settlement. -/
set_option autoImplicit false

namespace Percolator.Futarchy
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def settle (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Settle.count
    (fun i => Handler.entry settleHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def cancel (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Cancel.count
    (fun i => Handler.entry cancelHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy

namespace Percolator.Futarchy.Claims
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def create (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Init.count
    (fun i => Handler.entryPda (authorityOf Init.record Init.authority) initHandler Err.invalidArgument (input := i))
    Err.invalidArgument input)

def split (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.split Err.invalidArgument (input := i)) Err.invalidArgument input)

def merge (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.merge Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeem (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Move.count
    (fun i => Handler.entryPda ((authorityOf Move.record Move.authority).storedBump Move.record Vault.bumpOff)
      Move.redeem Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy.Claims

namespace Percolator.Futarchy.Spot
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def sell (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((authorityOf Swap.pool Swap.authority).storedBump Swap.pool Pool.bumpOff)
      (Swap.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def buy (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((authorityOf Swap.pool Swap.authority).storedBump Swap.pool Pool.bumpOff)
      (Swap.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

def collectBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Sweep.count
    (fun i => Handler.entryPda ((authorityOf Sweep.pool Sweep.authority).storedBump Sweep.pool Pool.bumpOff)
      (Sweep.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def collectQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Sweep.count
    (fun i => Handler.entryPda ((authorityOf Sweep.pool Sweep.authority).storedBump Sweep.pool Pool.bumpOff)
      (Sweep.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy.Spot

namespace Percolator.Futarchy.LP
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

def release (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Close.count
    (fun i => Handler.entry closeHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeemBase (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Redeem.count
    (fun i => Handler.entryPda ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff)
      (Redeem.handler false) Err.invalidArgument (input := i)) Err.invalidArgument input)

def redeemQuote (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Redeem.count
    (fun i => Handler.entryPda ((Spot.authorityOf Redeem.pool Redeem.authority).storedBump Redeem.pool Spot.Pool.bumpOff)
      (Redeem.handler true) Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy.LP

namespace Percolator.Futarchy.Live
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

-- Scope the elaboration budget to expansion of the signed 26-account handler.
set_option maxHeartbeats 1200000 in
def exchange (input : Ptr) : SolanaM Unit :=
  unroll_entry [Swap.specs, Swap.distinct, Swap.pay, Swap.claim, Swap.receiveInput, Swap.payOutput]
    (CheckedDispatch.exactly Swap.count
    (fun i => Handler.entryPda ((Spot.authorityOf Swap.pool Swap.authority).storedBump Swap.pool Spot.Pool.bumpOff)
      swapHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def emptyClaim (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Claims.Move.count
    (fun i => Handler.entry Swap.emptyHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy.Live

namespace Percolator.Futarchy.Seed
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPdaExt
open Percolator.Reward.Handlers

def bindPool (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Bind.count
    (fun i => Handler.entryPda (Spot.authorityOf Bind.pool Bind.authority) bindHandler Err.invalidArgument (input := i))
    Err.invalidArgument input)

def initAuction (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Setup.count
    (fun i => Handler.entryPda rewardAuthority setupHandler Err.invalidArgument (input := i))
    Err.invalidArgument input)

def startAuction (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Start.count
    (fun i => Handler.entryPda (startAuthority.storedBump Start.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      roundHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def bid (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Bid.count
    (fun i => Handler.entry bidHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def settleAuction (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Percolator.Reward.Handlers.Settle.count
    (fun i => Handler.entryPda (settleAuthority.storedBump Percolator.Reward.Handlers.Settle.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      awardHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def payout (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Claim.count
    (fun i => Handler.entry payoutHandler getClockSlot Err.invalidArgument (input := i)) Err.invalidArgument input)

def lpAuthority : PdaCheck (Fin Activate.count) where
  tag := Percolator.Reward.TAG_REW_AUTH
  seed1 := .account Activate.config
  account := Activate.authority

def activate (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Activate.count
    (fun i => Handler.entryPda (lpAuthority.storedBump Activate.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      activateHandler Err.invalidArgument (input := i)) Err.invalidArgument input)

def abandon (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.exactly Start.count
    (fun i => Handler.entryPda (startAuthority.storedBump Start.config Percolator.Reward.Rec.Reward.pdaBumpOff)
      Shortfall.handler Err.invalidArgument (input := i)) Err.invalidArgument input)

end Percolator.Futarchy.Seed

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

-- Keep Governance's realm, numbering, mint snapshot and voting deadline.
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
   (6, Seed.bindPool), (7, Spot.sell), (8, Spot.buy), (9, Spot.collectBase), (10, Spot.collectQuote),
   (11, start), (12, LP.release), (13, LP.redeemBase), (14, LP.redeemQuote), (15, Live.exchange),
   (16, configure), (17, issue), (18, observe), (19, sealDecision), (20, openRealm), (21, propose),
   (22, Live.emptyClaim), (23, Seed.initAuction), (24, Seed.startAuction), (25, Seed.bid),
   (26, Seed.settleAuction), (27, Seed.payout), (28, Seed.activate), (29, Seed.abandon)]

def dispatch (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

end Percolator.Futarchy.Timed
