import PhysicalPnp.PairHiddenQuantumMeter
import PhysicalPnp.PairHiddenQuantumSATRaw
import PhysicalPnp.PairHiddenQuantumWitness

/-! Connect each spectral weight in the cold witness protocol to an actual
Hamiltonian eigenstate. Every two-site effect has the same expectation
throughout this whole family, for every strictly positive defect weight. -/

namespace PhysicalPnp.PairHiddenQuantumThermalReadout

open PairHiddenQuantumCold (blocks Labels cost cold)
open PairHiddenQuantumMeter (PairTable ensemble)
open PairHiddenQuantumTensor (Site)
open PairHiddenQuantumSAT (graph hamiltonian)

theorem eigen (w : Word) (m : Labels (blocks w)) :
    hamiltonian (PairQuantumRawLayout.formula w) (graph m) = (cost w m : ℂ) • graph m :=
  PairHiddenQuantumSAT.hamiltonian_eigen _ _

theorem pair (w : Word) (q : ℚ) (pos : 0 < q) (i j : Site (blocks w))
    (distinct : i ≠ j) (effect : PairTable) :
    ensemble (fun m => q ^ cost w m) i j effect = (1/4 : ℂ) * Matrix.trace effect :=
  PairHiddenQuantumMeter.ensemble_eq _ (Gibbs.partition_pos (cost w) pos) i j distinct effect

/-- Same public input, same preparation, local meter and checked global readout. -/
theorem cold_experiment (w : Word) (i j : Site (blocks w)) (distinct : i ≠ j) (effect : PairTable) :
    ensemble (fun m => cold (blocks w) ^ cost w m) i j effect = (1/4 : ℂ) * Matrix.trace effect ∧
    (HistoryCNF.BinarySAT w → 4/5 ≤ PairHiddenQuantumWitness.checkedSuccess w (cold (blocks w))) ∧
    (¬HistoryCNF.BinarySAT w → PairHiddenQuantumWitness.checkedSuccess w (cold (blocks w)) = 0) := by
  refine ⟨pair w _ ?_ i j distinct effect, PairHiddenQuantumWitness.rates w⟩
  unfold PairHiddenQuantumCold.cold
  positivity

end PhysicalPnp.PairHiddenQuantumThermalReadout
