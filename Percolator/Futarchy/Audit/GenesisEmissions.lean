import Percolator.Futarchy.Impl.GenesisEmissions

/-! The elected curve is the only source of the distributor's instructions.
    A successful activation includes both initial targets in this order. -/
set_option autoImplicit false

namespace Percolator.Futarchy.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Emissions
open Percolator.Futarchy.Genesis.Emissions.Activate

def GenesisEmissionElection : Prop := ∀ (sig : PdaSigner (Fin count)) (t : UInt64)
    (a : Query.Inputs (Fin count)) (v : Election),
  let b := Book.readBytes (a.acct book).data
  let e := Entry.readBytes (a.acct row).data
  let p := Plan.readBytes (a.acct plan).data
  (activate sig t).read.eval a = .ok v →
    0 < b.phase ∧ b.winner = a.key plan ∧ p.book = a.key book ∧
    e.plan = a.key plan ∧ e.lp = 1 ∧ e.claimed = 1 ∧ e.recipient = b.lpVault ∧
    b.insurance = a.key insurance ∧ b.buffer = a.key buffer ∧ b.mint = a.key coin ∧
    b.distributor = a.key distributor ∧ b.mintAuthority = a.key auth ∧ b.incProgram = a.key inc ∧
    v.realm = b.dao ∧ v.receiptProgram = b.insProgram ∧ v.governance = (a.acct book).owner ∧
    v.program = a.key inc ∧
    v.terms = ⟨p.initialReward, p.ramp, p.terminal, p.epochSlots, p.delayEpochs, p.maxTargets,
      p.insuranceWeight, p.bufferWeight⟩

def GenesisEmissionPermissions : Prop :=
  permissionSpecs = [(0, {signer := true, writable := true}), (1, {writable := true, exactSize := some 0}),
    (2, {writable := true}), (3, {writable := true})]

def GenesisEmissionOrder : Prop := ∀ (sig : PdaSigner (Fin count)) (t : UInt64) (v : Election)
    (p : Query.Cursor (Fin count)),
  (activate sig t).after v t () p = (do
    allocate.toAfterSigned sig () t () p
    assign.toAfterSigned sig v t () p
    initCpi.toAfterSigned sig v t () p
    (addPool false).toAfterSigned sig v t () p
    (addPool true).toAfterSigned sig v t () p)

def GenesisEmissionAuthority : Prop := ∀ (v : Election) (t : UInt64),
  distributorCheck = {tag := 0x636e6967, seed1 := .account book, account := distributor} ∧
  initCpi.target = .field book Book.incProgramOff ∧
  (addPool false).target = .field book Book.incProgramOff ∧
  (addPool true).target = .field book Book.incProgramOff ∧
  (initCpi.entries v t ()).list = [(distributor, true, true), (coin, false, false), (auth, false, false)]

private def words (k : Pubkey) : List IxAtom :=
  [.u64 k.w0, .u64 k.w1, .u64 k.w2, .u64 k.w3]

/-- The pinned consumer gets precisely the six curve settings, governance
    identity and two distinct pool weights selected in Genesis. -/
def GenesisEmissionPayload : Prop := ∀ (v : Election) (t : UInt64),
    (initCpi.data v t ()).atoms =
      [.u8 0, .u64 v.terms.initial, .u64 v.terms.ramp, .u64 v.terms.terminal,
       .u64 v.terms.slots, .u64 v.terms.delay, .u64 v.terms.maxTargets] ++
      words v.governance ++ words v.realm ∧
    ((addPool false).data v t ()).atoms =
      [.u8 5, .u8 1] ++ words v.receiptProgram ++ [.u64 v.terms.insuranceWeight, .u8 0] ∧
    ((addPool true).data v t ()).atoms =
      [.u8 5, .u8 2] ++ words v.receiptProgram ++ [.u64 v.terms.bufferWeight, .u8 1] ∧
    ((addPool false).entries v t ()).list =
      [(distributor, true, true), (insuranceTarget, true, false),
       (payer, true, true), (sys, false, false), (insurance, false, false)] ∧
    ((addPool true).entries v t ()).list =
      [(distributor, true, true), (bufferTarget, true, false),
       (payer, true, true), (sys, false, false), (buffer, false, false)]

def GenesisEmissionBounds : Prop := ∀ (sig : PdaSigner (Fin count)) (slot : UInt64),
  (activate sig slot).toUpdateN.Bounded ∧ (activate sig slot).toUpdateN.Safe

end Percolator.Futarchy.Audit
