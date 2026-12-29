import Percolator.Futarchy.Audit.GenesisEmissions
import LeanSVM.Verify.DslAuto

set_option autoImplicit false
namespace Percolator.Futarchy.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator.Futarchy.Audit Percolator.Futarchy.Genesis Percolator.Futarchy.Genesis.Emissions

theorem genesisEmissionElection : GenesisEmissionElection := by
  intro sig t a v
  dsimp only
  intro ok
  svm_query_ok [activate, Book.q.phase, Book.q.winner, Plan.q.book, Entry.q.plan, Entry.q.lp,
    Entry.q.claimed, Entry.q.recipient, Book.q.lpVault, Book.q.insurance, Book.q.buffer, Book.q.mint,
    Book.q.distributor, Book.q.mintAuthority, Book.q.incProgram, Plan.q.initialReward, Plan.q.ramp,
    Plan.q.terminal, Plan.q.epochSlots, Plan.q.delayEpochs, Plan.q.maxTargets,
    Plan.q.insuranceWeight, Plan.q.bufferWeight, readOwner, readKey, pubkeyField] at ok
  dsimp (config := { instances := true }) only [Query.Key.get] at ok
  obtain ⟨_, _, phase, winner, parent, entry, lp, paid, vault, ins, buf, asset, cfg, auth, inc, rfl⟩ := ok
  exact ⟨phase, of_decide_eq_true winner, of_decide_eq_true parent, of_decide_eq_true entry,
    lp, paid, of_decide_eq_true vault, of_decide_eq_true ins, of_decide_eq_true buf,
    of_decide_eq_true asset, of_decide_eq_true cfg, of_decide_eq_true auth,
    of_decide_eq_true inc, rfl, rfl, rfl, rfl, rfl⟩

theorem genesisEmissionPermissions : GenesisEmissionPermissions := rfl

theorem genesisEmissionOrder : GenesisEmissionOrder := fun _ _ _ _ => rfl
theorem genesisEmissionAuthority : GenesisEmissionAuthority :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem genesisEmissionPayload : GenesisEmissionPayload :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem genesisEmissionBounds : GenesisEmissionBounds := by
  intro sig slot
  constructor
  · dsl_bounded activate sig slot
  · dsl_safe activate sig slot

end Percolator.Futarchy.Proofs
