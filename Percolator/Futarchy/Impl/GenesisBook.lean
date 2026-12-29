import Percolator.Futarchy.Impl.SpotPool
import Percolator.Futarchy.Impl.Resolve

/-! Genesis accounts. Only the initial issue is promised to recipients.
    Insurance and buffer amounts are measured in nominal quote atoms. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Genesis
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.Query

abbrev bookTag : UInt32 := 0x4e454747

@[inline] def authorityOf {n : Nat} (book authority : Fin n) : PdaCheck (Fin n) where
  tag := bookTag
  seed1 := .account book
  account := authority

@[inline] def fresh {ι : Type} (size : UInt64) : AccountSpec ι :=
  { writable := true, signer := true, owner := .program, minSize := size,
    exactSize := some size, tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

svm_struct Book marker "GGEN" where
  | bump : u8 @ 4
  | phase : u8 @ 5
  | reserved : u16 @ 6
  | supply : u64 @ 8
  | remaining : u64 @ 16
  | principal : u64 @ 24
  | voted : u64 @ 32
  | start : u64 @ 40
  | depositEnd : u64 @ 48
  | voteEnd : u64 @ 56
  | triggerEnd : u64 @ 64
  | claimSlots : u64 @ 72
  | deadline : u64 @ 80
  | winner : pubkey @ 88
  | dao : pubkey @ 120
  | mint : pubkey @ 152
  | vault : pubkey @ 184
  | quote : pubkey @ 216
  | insurance : pubkey @ 248
  | buffer : pubkey @ 280
  | insProgram : pubkey @ 312
  | pool : pubkey @ 344
  | lpVault : pubkey @ 376
  | distributor : pubkey @ 408
  | mintAuthority : pubkey @ 440
  | incProgram : pubkey @ 472
  | lpAuthority : pubkey @ 504

svm_struct Plan marker "GPLN" where
  | allocated : u64 @ 8
  | support : u64 @ 16
  | stakeBps : u64 @ 24
  | feeBps : u64 @ 32
  | lpCoin : u64 @ 40
  | quoteTarget : u64 @ 48
  | entries : u64 @ 56
  | book : pubkey @ 64
  | author : pubkey @ 96
  | initialReward : u64 @ 128
  | ramp : u64 @ 136
  | terminal : u64 @ 144
  | epochSlots : u64 @ 152
  | delayEpochs : u64 @ 160
  | maxTargets : u64 @ 168
  | insuranceWeight : u64 @ 176
  | bufferWeight : u64 @ 184
  | insuranceFloor : u64 @ 192
  | bufferFloor : u64 @ 200
  | quoteVault : pubkey @ 208

svm_struct Entry marker "GROW" where
  | lp : u8 @ 4
  | claimed : u8 @ 5
  | reserved : u16 @ 6
  | amount : u64 @ 8
  | plan : pubkey @ 16
  | recipient : pubkey @ 48

svm_struct Ballot marker "GBAL" where
  | principal : u64 @ 8
  | weight : u64 @ 16
  | book : pubkey @ 24
  | owner : pubkey @ 56
  | choice : pubkey @ 88
  | insurance : u64 @ 120
  | buffer : u64 @ 128
  | insuranceReceipt : pubkey @ 136
  | bufferReceipt : pubkey @ 168

end Percolator.Futarchy.Genesis
