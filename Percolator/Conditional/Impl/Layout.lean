import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslBoundCpiExt
import Percolator.Reward.Records
import Percolator.Incentives.Records

/-! Account layouts for the conditional Reward experiment.
    Prices are quote atoms per lot. Counts, FIFO offsets and fills are in lots.
    User cash and token custody, including Session burn totals, are in atoms.
    World 0 is PASS or REVOKE. World 1 is FAIL or KEEP. Outcome 3 refunds. -/
set_option autoImplicit false
namespace Percolator.Conditional
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

svm_struct Terms marker "BTRM" where
  | realm        : pubkey @ 8
  | reward       : pubkey @ 40
  | incentives   : pubkey @ 72
  | incProgram   : pubkey @ 104
  | period       : u64    @ 136
  | interval     : u64    @ 144
  | batches      : u64    @ 152
  | low          : u64    @ 160
  | step         : u64    @ 168
  | lot          : u64    @ 176
  | depth        : u64    @ 184
  | feeRate      : u64    @ 192
  | proposalPot  : u64    @ 200
  | vetoPot      : u64    @ 208
  | exception    : u64    @ 216
  | epoch        : u64    @ 224
  | delay        : u64    @ 232

svm_struct Session marker "BSES" where
  | terms        : pubkey @ 8
  | reward       : pubkey @ 40
  | proposal     : pubkey @ 72
  | original     : pubkey @ 104
  | number       : u64    @ 136
  | first        : u64    @ 144
  | endSlot      : u64    @ 152
  | deadline     : u64    @ 160
  | budget       : u64    @ 168
  | vetoHeld     : u64    @ 176
  | virtual      : u64    @ 184
  | vetoVirtual  : u64    @ 192
  | outcome      : u64    @ 200
  | created      : u64    @ 208
  | combined     : u64    @ 216
  | gap          : u64    @ 224
  | passLo       : u64    @ 232
  | passHi       : u64    @ 240
  | failLo       : u64    @ 248
  | failHi       : u64    @ 256
  | passSpent    : u64    @ 264
  | failSpent    : u64    @ 272
  | passBurn     : u64    @ 280
  | failBurn     : u64    @ 288
  | used         : u64    @ 296

svm_struct Book marker "BBOK" where
  | decision     : pubkey @ 8
  | batch        : u64    @ 40
  | world        : u64    @ 48
  | first        : u64    @ 56
  | endSlot      : u64    @ 64
  | totalBid     : u64    @ 72
  | totalAsk     : u64    @ 80
  | closed       : u64    @ 88
  | tick         : u64    @ 96
  | price        : u64    @ 104
  | volume       : u64    @ 112
  | burn         : u64    @ 120
  | spent        : u64    @ 128
  | bid0         : u64    @ 136
  | bid1         : u64    @ 144
  | bid2         : u64    @ 152
  | bid3         : u64    @ 160
  | bid4         : u64    @ 168
  | bid5         : u64    @ 176
  | bid6         : u64    @ 184
  | bid7         : u64    @ 192
  | ask0         : u64    @ 200
  | ask1         : u64    @ 208
  | ask2         : u64    @ 216
  | ask3         : u64    @ 224
  | ask4         : u64    @ 232
  | ask5         : u64    @ 240
  | ask6         : u64    @ 248
  | ask7         : u64    @ 256
  | payer        : pubkey @ 264

svm_struct Position marker "BPOS" where
  | decision     : pubkey @ 8
  | user         : pubkey @ 40
  | cash         : u64    @ 72
  | stock        : u64    @ 80
  | yesCash      : u64    @ 88
  | noCash       : u64    @ 96
  | yesCoin      : u64    @ 104
  | noCoin       : u64    @ 112
  | fees         : u64    @ 120
  | pending      : u64    @ 128
  | yesBatch     : u64    @ 136
  | noBatch      : u64    @ 144
  | yesSide      : u64    @ 152
  | noSide       : u64    @ 160

svm_struct Ticket marker "BTKT" where
  | book         : pubkey @ 8
  | position     : pubkey @ 40
  | buy          : u64    @ 72
  | tick         : u64    @ 80
  | lots         : u64    @ 88
  | prior        : u64    @ 96
  | done         : u64    @ 104
  | payer        : pubkey @ 112

@[inline] def unused {ι : Type} (bytes : UInt64) : AccountSpec ι :=
  { owner := .program, minSize := bytes, exactSize := some bytes, signer := true,
    writable := true, tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

end Percolator.Conditional
