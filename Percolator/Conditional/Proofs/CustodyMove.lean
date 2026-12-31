import Percolator.Conditional.Audit.Custody
import Percolator.Conditional.Proofs.Records
import Percolator.Conditional.Proofs.Program
import Percolator.Conditional.Proofs.CustodyTransfer
import Percolator.Conditional.ReadProofs

/-! The opcode fixes the mint, escrow, balance word, direction and instruction length. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs.CustodyMove
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch
open Percolator.Conditional.Custody.Move Percolator.Conditional.Audit.Custody
open Percolator.Reward.Rec (Reward)

abbrev gate := rewardAuthority.storedBump config Reward.pdaBumpOff

def size (out : Bool) : UInt64 := if out then 1 else 9

def quantity (out : Bool) : Query (Fin count) (size out).toNat UInt64 := by
  cases out
  · exact Query.arg 1
  · exact Query.pure 0

def offset (coin : Bool) : UInt64 := if coin then Position.stockOff else Position.cashOff

def move (op : UInt8) (coin out : Bool) :=
  handler (l := size out) op.toUInt64 coin out
    (if coin then Reward.targetMintOff else Reward.quoteMintOff)
    (if coin then Reward.targetEscrowOff else Reward.quoteVaultOff)
    (offset coin) (quantity out)

def instruction (out : Bool) := if out then withdraw else deposit

theorem safe (op : UInt8) (coin out : Bool) (s : PdaSigner (Fin count)) (now : UInt64) :
    (move op coin out s now).toUpdateN.Safe := by
  refine (move op coin out s now).toVerifiedHandlerN.safe
    (tSpecs := vec2 (Position.account {writable := true}) (Reward.account {writable := true}))
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => cases coin <;> dsl_words
    | 1 => dsl_words

theorem clean (op : UInt8) (coin out : Bool) (s : PdaSigner (Fin count)) (t : UInt64) (i : Fin 2) :
    (move op coin out s t).targets i ≠ (instruction out).src ∧
    (move op coin out s t).targets i ≠ (instruction out).dst := by
  change vec2 position config i ≠ _ ∧ vec2 position config i ≠ _
  match i with
  | 0 => cases out <;> decide
  | 1 => cases out <;> decide

variable {op : UInt8} (d : Call op)

noncomputable def view (coin out : Bool) : View :=
  ⟨balance coin (trader d).before, if out then 0 else byteArrayReadU64 d.ix 1,
    (session d).before.outcome, (trader d).before.pending, (session d).before.endSlot,
    byteArrayRead (d.c.acctOrEmpty (d.key mint)).data 44, (gate.signer d.inputs).bump,
    coin, (reward d).before.pendingClaims⟩

private theorem seen {v : View} (coin out : Bool)
    (signed : d.key user ∈ d.sg) (pda : gate.matchesPda d.inputs = true)
    (funded : (d.c.acctOrEmpty (d.key vault)).lamports ≠ 0)
    (read : (move op coin out (gate.signer d.inputs) d.c.slot).read.eval d.inputs = .ok v) :
    Bound d coin ∧ d.ix.size = (size out).toNat ∧ v = view d coin out := by
  have qty : (quantity out).eval d.inputs = .ok (if out then 0 else byteArrayReadU64 d.ix 1) := by
    cases out <;> rfl
  query_ok [move, handler, DslPubkeyQuery.requireKeyEqConst_eval_ok_iff, Position.q.decision, Position.q.user,
    Session.q.reward, Session.eval_q.outcome, Position.eval_q.pending, Session.eval_q.endSlot, qty] at read
  obtain ⟨len, _, market, owner, budget, asset, escrow, _, walletOwner, _, vaultOwner, rfl⟩ := read
  refine ⟨⟨signed, pda, market, owner, budget, ?_, ?_, walletOwner, vaultOwner, funded⟩, ?_, ?_⟩
  · cases coin <;> exact asset
  · cases coin <;> exact escrow
  · cases out
    · exact (d.ix_size_iff 9 (by decide)).mp len
    · exact (d.ix_size_iff 1 (by decide)).mp len
  · cases coin <;> rfl

private def put (coin : Bool) (amount : UInt64) : List Position.Put :=
  if coin then [.stock amount] else [.cash amount]

private theorem wroteBack (coin out : Bool) (ok : d.ok) (n : d.metas.length = count) (diff : d.Distinct)
    (record : IsRecord (trader d).old d.pid Position.size Position.marker)
    (cfg : IsRecord (reward d).old d.pid Reward.size Reward.marker)
    (r : Plan) (wrote : WroteBut d.c d.committed d.pid
      [(d.key position, [(offset coin, r.balance)]), (d.key config, [(Reward.pendingClaimsOff, r.claims)])]
      [d.key (source out), d.key (destination out)]) :
    d.OnlyChanges [d.key position, d.key wallet, d.key vault, d.key config] ∧
    (trader d).OnlyDataChanges ∧ (trader d).after = update coin (trader d).before r.balance ∧
    (reward d).OnlyDataChanges ∧ (reward d).after = { (reward d).before with pendingClaims := r.claims } := by
  have free : d.key position ∉ [d.key (source out), d.key (destination out)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n diff (by cases out <;> decide),
      d.apart_of_distinct n diff (by cases out <;> decide)⟩
  have separate : d.key config ∉ [d.key (source out), d.key (destination out)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨d.apart_of_distinct n diff (by cases out <;> decide),
      d.apart_of_distinct n diff (by cases out <;> decide)⟩
  have new := d.newData ok wrote (i := position) (.head _) free record.1 Position.readBytes
  have fresh := d.newData ok wrote (i := config) (.tail _ (.head _)) separate cfg.1 Reward.readBytes
  refine ⟨d.onlyChanges wrote (fun p listed => ?_) (fun k called => ?_),
    d.onlyData ok wrote (i := position) (.head _) free record.1 Position.readBytes, ?_,
    d.onlyData ok wrote (i := config) (.tail _ (.head _)) separate cfg.1 Reward.readBytes, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact .head _
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at called
    rcases called with rfl | rfl <;> cases out
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.head _)
  · have data : (trader d).new.data =
        DslLifecycle.applyWordsBytes (trader d).old.data [(offset coin, r.balance)] :=
      (congrArg ChainAcct.data new).trans (TypedRecord.afterWrites_eq _ _)
    have words : [(offset coin, r.balance)] = (Position.set (put coin r.balance)).words := by cases coin <;> rfl
    change Position.readBytes (trader d).new.data = _
    rw [data, words, Position.readBytes_set _ _ (Nat.le_of_eq record.2.2.1.symm)]
    cases coin <;> rfl
  · let cs : List Reward.Put := [.pendingClaims r.claims]
    have data : (reward d).new.data = DslLifecycle.applyWordsBytes (reward d).old.data (Reward.set cs).words :=
      (congrArg ChainAcct.data fresh).trans (TypedRecord.afterWrites_eq _ _)
    change Reward.readBytes (reward d).new.data = _
    rw [data]
    exact Reward.readBytes_set _ cs (Nat.le_of_eq cfg.2.2.1.symm)

/-- The transfer and the position write belong to the same successful attempt. -/
theorem delivered (coin out : Bool)
    (row : (op, exactly count (Handler.entryPda gate (move op coin out) Err.invalidArgument)
      Err.invalidArgument) ∈ rows)
    (bound : ∀ s t, (move op coin out s t).toUpdateN.Bounded)
    (ok : d.ok) :
    d.Distinct ∧ Bound d coin ∧ d.OnlyChanges [d.key position, d.key wallet, d.key vault, d.key config] ∧
    (trader d).OnlyDataChanges ∧ d.ix.size = (size out).toNat ∧
    ∃ r : Plan, (transferPlan out (view d coin out) d.c.slot).eval = .ok r ∧
      (trader d).after = update coin (trader d).before r.balance ∧
      (reward d).OnlyDataChanges ∧ (reward d).after = { (reward d).before with pendingClaims := r.claims } ∧
      (∃ call, d.calls = [call] ∧ call.Is splTokenProgId
        [(d.key (source out), true, false), (d.key mint, false, false),
          (d.key (destination out), true, false), (d.key (signer out), false, true)]
        (CallRecord.transferCheckedData r.amount (byteArrayRead (d.c.acctOrEmpty (d.key mint)).data 44))) ∧
      Transferred d.c d.committed (d.key mint) (d.key (source out)) (d.key (destination out))
        (d.key (signer out)) r.amount := by
  obtain ⟨n, diff, pda, specs, v, r, sent⟩ :=
    CustodyTransfer.sent d (move op coin out) (instruction out) (Program.routes row)
      (fun s => safe _ _ _ s _) (fun s => bound s _)
      (by intro s v r p; cases out <;> rfl) (by cases out <;> rfl) (by cases out <;> decide)
      (fun s => clean op coin out s _) ok
  have signed : d.key user ∈ d.sg := of_decide_eq_true
    ((specs _ (.tail _ (.tail _ (.tail _ (.head _))))).signer rfl)
  have record : IsRecord (trader d).old d.pid Position.size Position.marker :=
    ((d.sat_record position (Position.account {writable := true}) (size := Position.size)
      (marker := Position.marker) rfl rfl rfl rfl (by decide)).mp (specs _ (.head _))).2.2
  have cfg : IsRecord (reward d).old d.pid Reward.size Reward.marker :=
    ((d.sat_record config (Reward.account {writable := true}) (size := Reward.size)
      (marker := Reward.marker) rfl rfl rfl rfl (by decide)).mp (specs _ (.tail _ (.tail _ (.head _))))).2.2
  have funded : (d.c.acctOrEmpty (d.key vault)).lamports ≠ 0 :=
    (specs _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).lamports rfl
  obtain ⟨bindings, len, rfl⟩ := seen d coin out signed pda funded sent.read
  have wrote : WroteBut d.c d.committed d.pid
      [(d.key position, [(offset coin, r.balance)]), (d.key config, [(Reward.pendingClaimsOff, r.claims)])]
      [d.key (source out), d.key (destination out)] := by
    cases out <;> exact sent.wrote
  obtain ⟨changes, onlyData, after, data, escrow⟩ := wroteBack d coin out ok n diff record cfg r wrote
  refine ⟨diff, bindings, changes, onlyData, len, r, sent.computed, after, data, escrow, ?_, ?_⟩
  · cases out <;> exact sent.call
  · cases out <;> exact sent.moved

end Percolator.Conditional.Proofs.CustodyMove
