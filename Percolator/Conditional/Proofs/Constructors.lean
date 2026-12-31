import Percolator.Conditional.Audit.Constructors
import Percolator.Conditional.Proofs.Program
import Percolator.Governance.Proofs.OpenRealm

/-!
# The two governance constructors under their conditional opcodes

Use the Governance proof of each record layout. Instantiate the SDK's
admission and write rules on the new dispatcher, including the actual
opcode, instead of assuming a call to Governance also took place.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Percolator.Conditional.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Conditional.Audit
open Percolator.Governance.Audit (vaultSeeds OnlyFor IsKind)
open Percolator.Conditional.Proofs.Program (dispatch_eq)

namespace Realm
open LeanSVM.Verify.DslPdaExt
open GovernanceModule.OpenRealm (handler vaultAuthority)
open Percolator.Governance.Proofs.OpenRealm (safe bounded realmWords realm_all)

private theorem member : ((6 : UInt8), exactly 4 (Handler.entryPda vaultAuthority handler GErr.aliased)
    Err.invalidArgument) ∈ Percolator.Conditional.rows := by
  have h : openRealm = exactly 4 (Handler.entryPda vaultAuthority handler GErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← h]
  simp [Percolator.Conditional.rows]

theorem canonical_eq (d : Audit.OpenRealm) :
    vaultAuthority.canonical d.inputs = tryFindPda (vaultSeeds d.realm.key) (pubkeyToBytes d.pid) := by
  unfold PdaSeeds.canonical
  exact congrArg (tryFindPda · _) ((List.append_nil _).trans (List.append_nil _))

theorem address_bump (d : Audit.OpenRealm) (ok : vaultAuthority.matchesPda d.inputs = true) :
    CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key (vaultAuthority.bump d.inputs) := by
  rw [PdaCheck.matchesPda_iff, canonical_eq] at ok
  exact ok

theorem address_iff (d : Audit.OpenRealm) : vaultAuthority.matchesPda d.inputs = true ↔
    AtCanonical (vaultSeeds d.realm.key) d.pid d.authority.key := by
  refine ⟨fun ok => ⟨_, address_bump d ok⟩, fun ⟨bump, found⟩ => ?_⟩
  unfold CanonicalBump at found
  have same : vaultAuthority.bump d.inputs = bump := by
    unfold PdaCheck.bump
    rw [canonical_eq, found]
    rfl
  rw [PdaCheck.matchesPda_iff, canonical_eq, same]
  exact found
theorem mint_iff (d : Audit.OpenRealm) : GovernanceModule.OpenRealm.mintOk.eval d.inputs = .ok () ↔
    d.mint.old.owner = splTokenProgId ∧ byteArrayRead d.mint.old.data 45 = 1 ∧
      byteArrayReadU32 d.mint.old.data 46 = 0 := by
  dsl_unpack GovernanceModule.OpenRealm.mintOk
  rw [DslPubkeyQuery.requireKeyEqConst_eval_ok_iff]
  rfl

theorem vault_iff (d : Audit.OpenRealm) : GovernanceModule.OpenRealm.vaultOk.eval d.inputs = .ok () ↔
    d.vault.old.splMint = d.mint.key ∧ d.vault.old.splOwner = d.authority.key ∧ d.vault.old.splDelegateOpt = 0 ∧
      d.vault.old.splState = 1 ∧ d.vault.old.splIsNative = 0 ∧ d.vault.old.splCloseAuthOpt = 0 := by
  dsl_unpack GovernanceModule.OpenRealm.vaultOk
  rfl

/-- What the handler reads. -/
theorem read_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) (v : GovernanceModule.OpenRealm.Terms) :
    (handler signer d.c.slot).read.eval d.inputs = .ok v ↔
      GovernanceModule.OpenRealm.mintOk.eval d.inputs = .ok () ∧
      GovernanceModule.OpenRealm.vaultOk.eval d.inputs = .ok () ∧
      0 < d.period ∧ ⟨d.mint.key, d.vault.key, d.period⟩ = v := by
  dsl_unpack handler
  rfl

/-- The sizes of the accounts, as the handler reads them. -/
theorem size_iff (d : Audit.OpenRealm) (i : Fin 4) (size : UInt64) :
    UInt64.ofNat (d.inputs.acct i).data.size = size ↔ (d.c.acctOrEmpty (d.key i)).data.size = size.toNat := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  constructor
  · intro same
    rw [← same, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt small).symm
  · intro same
    change UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size = size
    rw [same, UInt64.ofNat_toNat]

theorem specs_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) :
    (∀ p ∈ (handler signer d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.realm.writable ∧ d.realm.signed ∧ IsRecord d.realm.old d.pid GovRealm.size 0) ∧
      d.mint.old.data.size = 82 ∧
      d.vault.old.owner = d.mint.old.owner ∧ d.vault.old.lamports ≠ 0 ∧ d.vault.old.data.size = 165 := by
  constructor
  · intro all
    have realm := all _ (List.Mem.head _)
    have mint := all _ (List.Mem.tail _ (List.Mem.head _))
    have vault := all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have record := (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp realm
    exact ⟨⟨record.1 rfl, record.2.1 rfl, record.2.2⟩, (size_iff d _ 82).mp (mint.exactSize _ rfl), vault.owner,
      vault.lamports rfl, (size_iff d _ 165).mp (vault.exactSize _ rfl)⟩
  · rintro ⟨⟨writable, signed, record⟩, mintSize, owner, live, vaultSize⟩
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩
    · exact (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => writable, fun _ => signed, record⟩
    · have size := (size_iff d 1 82).mpr mintSize
      exact {
        writable := nofun
        signer := nofun
        owner := trivial
        minSize := fun _ => UInt64.le_of_eq size.symm
        magic := nofun
        tag := nofun
        lamports := nofun
        exactSize := fun _ same => (Option.some.inj same) ▸ size }
    · have size := (size_iff d 2 165).mpr vaultSize
      exact {
        writable := nofun
        signer := nofun
        owner := owner
        minSize := fun _ => UInt64.le_of_eq size.symm
        magic := nofun
        tag := nofun
        lamports := fun _ => live
        exactSize := fun _ same => (Option.some.inj same) ▸ size }

/-- The conditions, for a call that has the data. -/
theorem meets_iff (d : Audit.OpenRealm) (signer : PdaSigner (Fin 4)) :
    d.Meets (handler signer d.c.slot) ↔
      (d.metas.length = 4 ∧ d.Distinct) ∧ 0 < d.period ∧
      (d.realm.signed ∧ d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size 0) ∧
      NobodyCanFreeze d.mint.old ∧ OnlyFor d.vault.old d.mint.key d.authority.key := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, -⟩
    obtain ⟨mintOk, vaultOk, positive, -⟩ := (read_iff d signer v).mp read
    obtain ⟨⟨writable, signed, record⟩, mintSize, owner, live, vaultSize⟩ := (specs_iff d signer).mp sat
    obtain ⟨spl, initialized, free⟩ := (mint_iff d).mp mintOk
    obtain ⟨ofMint, ofAuthority, noDelegate, state, plain, noClose⟩ := (vault_iff d).mp vaultOk
    exact ⟨⟨count, distinct⟩, positive, ⟨signed, writable, record⟩, ⟨spl, mintSize, initialized, free⟩,
      ⟨owner.trans spl, vaultSize, state⟩, live, ofMint, ofAuthority, noDelegate, noClose, plain⟩
  · rintro ⟨⟨count, distinct⟩, positive, ⟨signed, writable, record⟩, ⟨spl, mintSize, initialized, free⟩,
      ⟨owner, vaultSize, state⟩, live, ofMint, ofAuthority, noDelegate, noClose, plain⟩
    exact ⟨count, distinct, (specs_iff d signer).mpr ⟨⟨writable, signed, record⟩, mintSize, owner.trans spl.symm, live,
      vaultSize⟩, _, (), (read_iff d signer _).mpr ⟨(mint_iff d).mpr ⟨spl, initialized, free⟩,
        (vault_iff d).mpr ⟨ofMint, ofAuthority, noDelegate, state, plain, noClose⟩, positive, rfl⟩, rfl⟩

theorem long (d : Audit.OpenRealm) (ok : d.ok) : 9 ≤ d.ix.size := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, _, _⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, -⟩ := Handler.ran_pda_from handler (fun _ => safe _ _) (fun _ => bounded _ _)
    d.fits same stack now none run
  exact long

theorem whoCan : OpenRealm.WhoCan := by
  intro d
  constructor
  · intro ok
    obtain ⟨met, pda⟩ := d.met_pda handler dispatch_eq member (fun _ => safe _ _) (fun _ => bounded _ _) ok
    obtain ⟨accounts, positive, realm, mint, vault⟩ := (meets_iff d _).mp met
    exact ⟨accounts, ⟨long d ok, positive⟩, realm, mint, vault, (address_iff d).mp pda⟩
  · rintro ⟨accounts, ⟨long, positive⟩, realm, mint, vault, address⟩
    exact d.meets_pda handler dispatch_eq member (fun _ => safe _ _) (fun _ => bounded _ _) (fun _ _ _ _ => rfl)
      (fun _ _ no => nomatch no) long ((meets_iff d _).mpr ⟨accounts, positive, realm, mint, vault⟩)
      ⟨trivial, trivial, trivial, trivial⟩ ((address_iff d).mpr address)

theorem wrote (d : Audit.OpenRealm) (ok : d.ok) :
    WroteBut d.c d.committed d.pid
      [(d.realm.key, realmWords (vaultAuthority.bump d.inputs) d.mint.key d.vault.key d.period)] [] ∧ d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, v, _, _, _, _, read, _, _, silent, wrote⟩ := Handler.ran_pda_no_call handler
    (fun _ => safe _ _) (fun _ => bounded _ _) (fun _ _ _ _ => rfl) d.fits ran
  obtain ⟨-, -, -, rfl⟩ := (read_iff d _ v).mp read
  exact ⟨.of_agree wrote (fun _ _ => rfl) wrote.slot, silent⟩

theorem effect : OpenRealm.Effect := by
  intro d ok
  have allowed := (whoCan d).mp ok
  obtain ⟨writes, silent⟩ := wrote d ok
  have live := allowed.realm.2.2.1
  have size := allowed.realm.2.2.2.2.1
  have pda := (address_iff d).mpr allowed.authority
  have data := d.newData ok writes (List.Mem.head _) nofun live GovRealm.readBytes
  refine ⟨⟨_, address_bump d pda, ?_⟩, d.onlyData ok writes (List.Mem.head _) nofun live _,
    d.onlyChanges writes (fun p member => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) data).trans
      (realm_all d.realm.old size (vaultAuthority.bump d.inputs) d.mint.key d.vault.key d.period)
  · cases List.mem_singleton.mp member
    exact List.Mem.head _

theorem promises : OpenRealmPromises := ⟨whoCan, effect⟩

end Realm

namespace Proposal
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator.Governance.Proofs.Lock (add_ok)
open Percolator.Governance.Proofs.Propose (propose_safe propose_bounded isKind_iff proposalWords proposal_all realm_next)

private theorem member : ((7 : UInt8), exactly 3 (Handler.entry proposeHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ Percolator.Conditional.rows := by
  have h : propose = exactly 3 (Handler.entry proposeHandler getClockSlot GErr.aliased)
      Err.invalidArgument := funext fun _ => DslEvent.verifiedBody_eq ..
  rw [← h]
  simp [Percolator.Conditional.rows]

theorem small (d : Audit.Propose) (i : Fin 3) : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
  have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this

theorem mint_iff (d : Audit.Propose) :
    ({ minSize := 82 } : AccountSpec (Fin 3)).Sat d.inputs 2 ↔ 82 ≤ d.mint.old.data.size := by
  have small : d.mint.old.data.size < 2 ^ 64 := small d 2
  have same : (82 : UInt64) ≤ UInt64.ofNat d.mint.old.data.size ↔ 82 ≤ d.mint.old.data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
    rfl
  refine ⟨fun sat => same.mp (sat.minSize (by decide)), fun size => ?_⟩
  exact {
    writable := nofun
    signer := nofun
    owner := trivial
    minSize := fun _ => same.mpr size
    magic := nofun
    tag := nofun
    lamports := nofun
    exactSize := nofun }

theorem specs_iff (d : Audit.Propose) :
    (∀ p ∈ (proposeHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.realm.writable ∧ IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC) ∧
      (d.proposal.writable ∧ d.proposal.signed ∧ IsRecord d.proposal.old d.pid GovProposal.size 0) ∧
      82 ≤ d.mint.old.data.size := by
  have realm := d.sat_record 0 { (realmSpec : AccountSpec (Fin 3)) with writable := true } rfl rfl rfl rfl (by decide)
  constructor
  · intro all
    have first := realm.mp (all _ (List.Mem.head _))
    have second := (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mp (all _ (List.Mem.tail _ (List.Mem.head _)))
    exact ⟨⟨first.1 rfl, first.2.2⟩, ⟨second.1 rfl, second.2.1 rfl, second.2.2⟩,
      (mint_iff d).mp (all _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨⟨writable, record⟩, ⟨writable', signed, record'⟩, size⟩
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩
    · exact realm.mpr ⟨fun _ => writable, nofun, record⟩
    · exact (d.sat_record _ _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => writable', fun _ => signed, record'⟩
    · exact (mint_iff d).mpr size

/-- What the handler reads. -/
abbrev Read (d : Audit.Propose) : Proposed :=
  ⟨byteArrayRead d.ix 1, byteArrayRead d.ix 2, byteArrayReadU64 d.ix 3, byteArrayReadPubkey d.ix 11,
    byteArrayReadPubkey d.ix 43, d.realm.key, d.realm.before.nextProposalId, d.realm.before.votingPeriodSlots,
    d.mint.old.splSupply⟩

theorem read_iff (d : Audit.Propose) (v : Proposed) : (proposeHandler d.c.slot).read.eval d.inputs = .ok v ↔
    d.realm.before.mint = d.mint.key ∧ 0 < d.mint.old.splSupply ∧ IsKind (byteArrayRead d.ix 1) ∧ Read d = v := by
  rw [← isKind_iff]
  dsl_unpack proposeHandler
  constructor
  · rintro ⟨mint, positive, _, ⟨⟩, known, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, same⟩
    exact ⟨mint, positive, known, same⟩
  · rintro ⟨mint, positive, known, same⟩
    exact ⟨mint, positive, _, rfl, known, _, rfl, _, rfl, _, rfl, same⟩

theorem compute_iff (d : Audit.Propose) (new : Opened) :
    ((proposeHandler d.c.slot).compute (Read d) d.c.slot).eval = .ok new ↔
      (d.c.slot.toNat + d.realm.before.votingPeriodSlots.toNat < 2 ^ 64 ∧
        d.realm.before.nextProposalId.toNat + 1 < 2 ^ 64) ∧
      ⟨d.c.slot + d.realm.before.votingPeriodSlots, d.realm.before.nextProposalId + 1⟩ = new := by
  dsl_unpack proposeHandler
  constructor
  · rintro ⟨_, ends, _, next, rfl⟩
    obtain ⟨rfl, endFits⟩ := add_ok ends
    obtain ⟨rfl, nextFits⟩ := add_ok next
    exact ⟨⟨endFits ▸ UInt64.toNat_lt _, nextFits ▸ UInt64.toNat_lt _⟩, rfl⟩
  · rintro ⟨⟨endFits, nextFits⟩, rfl⟩
    exact ⟨_, ite_eq_left endFits, _, ite_eq_left nextFits, rfl⟩

/-- The conditions, for a call that has the data. -/
theorem meets_iff (d : Audit.Propose) (long : 75 ≤ d.ix.size) : d.Meets (proposeHandler d.c.slot) ↔ d.Allowed := by
  constructor
  · rintro ⟨count, distinct, sat, v, new, read, computed⟩
    obtain ⟨mint, positive, kind, rfl⟩ := (read_iff d v).mp read
    obtain ⟨fits, -⟩ := (compute_iff d new).mp computed
    obtain ⟨realm, ⟨writable, signed, record⟩, size⟩ := (specs_iff d).mp sat
    exact ⟨⟨count, distinct⟩, ⟨long, kind⟩, realm, ⟨signed, writable, record⟩, ⟨mint, size, positive⟩, fits⟩
  · rintro ⟨⟨count, distinct⟩, ⟨_, kind⟩, realm, ⟨signed, writable, record⟩, ⟨mint, size, positive⟩, fits⟩
    exact ⟨count, distinct, (specs_iff d).mpr ⟨realm, ⟨writable, signed, record⟩, size⟩, _, _,
      (read_iff d _).mpr ⟨mint, positive, kind, rfl⟩, (compute_iff d _).mpr ⟨fits, rfl⟩⟩

/-- What a successful call wrote. -/
theorem wrote (d : Audit.Propose) (ok : d.ok) : 75 ≤ d.ix.size ∧
    WroteBut d.c d.committed d.pid
      [(d.realm.key, [(48, d.realm.before.nextProposalId + 1)]),
        (d.proposal.key, proposalWords (byteArrayRead d.ix 1) (byteArrayRead d.ix 2) d.realm.key
          d.realm.before.nextProposalId (byteArrayReadPubkey d.ix 11) (byteArrayReadPubkey d.ix 43)
          (byteArrayReadU64 d.ix 3) (d.c.slot + d.realm.before.votingPeriodSlots) d.mint.old.splSupply)] [] ∧
    d.calls = [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Attempt.Routes.of_rows dispatch_eq member) ok)
  obtain ⟨_, _, same, stack, now, _, none, _, _, _, _, _, _, run, after, calls⟩ := ran
  obtain ⟨_, v, new, long, _, _, read, computed, silent, wrote⟩ := Handler.ran_no_call proposeHandler
    (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl) d.fits same stack now none run
  obtain ⟨-, -, -, rfl⟩ := (read_iff d v).mp read
  obtain ⟨-, rfl⟩ := (compute_iff d new).mp computed
  rw [← after] at wrote
  exact ⟨long, .of_agree wrote (fun _ _ => rfl) wrote.slot, calls.symm.trans silent⟩

theorem whoCan : Propose.WhoCan := by
  intro d
  constructor
  · intro ok
    exact (meets_iff d (wrote d ok).1).mp
      (d.met proposeHandler dispatch_eq member (propose_safe _) (propose_bounded _) ok)
  · intro allowed
    exact d.meets proposeHandler dispatch_eq member (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl)
      (fun p listed => List.mem_singleton.mp listed ▸ by decide) allowed.data.1
      ((meets_iff d allowed.data.1).mpr allowed)

theorem effect : Propose.Effect := by
  intro d ok
  obtain ⟨-, writes, silent⟩ := wrote d ok
  have allowed := (whoCan d).mp ok
  have realmLive := allowed.realm.2.1
  have live := allowed.proposal.2.2.1
  have proposal := d.newData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun live GovProposal.readBytes
  have realm := d.newData ok writes (List.Mem.head _) nofun realmLive GovRealm.readBytes
  refine ⟨?_, ?_, d.onlyData ok writes (List.Mem.tail _ (List.Mem.head _)) nofun live _,
    d.onlyData ok writes (List.Mem.head _) nofun realmLive _, d.onlyChanges writes (fun p listed => ?_) nofun, silent⟩
  · exact (congrArg (fun a : ChainAcct => GovProposal.readBytes a.data) proposal).trans
      (proposal_all d.proposal.old allowed.proposal.2.2.2.2.1 (byteArrayRead d.ix 1) (byteArrayRead d.ix 2) d.realm.key
        d.realm.before.nextProposalId (byteArrayReadPubkey d.ix 11) (byteArrayReadPubkey d.ix 43)
        (byteArrayReadU64 d.ix 3) (d.c.slot + d.realm.before.votingPeriodSlots) d.mint.old.splSupply)
  · exact (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) realm).trans
      (realm_next d.realm.old.data allowed.realm.2.2.2.1 (d.realm.before.nextProposalId + 1))
  · rcases List.mem_cons.mp listed with rfl | listed
    · exact List.Mem.head _
    · cases List.mem_singleton.mp listed
      exact List.Mem.tail _ (List.Mem.head _)

theorem promises : ProposePromises := ⟨whoCan, effect⟩

end Proposal
end Percolator.Conditional.Proofs
