import PhysicalPnp.QuantumCoolingPinnedClosed
import PhysicalPnp.QuantumCoolingPinnedBath
import PhysicalPnp.PairHiddenQuantumConjugation

/-! From a streaming scan of ordinary unit clauses to real graph-state
preparation and readout. For the open experiment the fair-tape mixture,
after the fixed circuit, equals the full quantum Gibbs density matrix. -/

namespace PhysicalPnp.QuantumCoolingPinned

open PairHiddenQuantumCircuit (rotate mix gateCount)
open PairHiddenQuantumTensor (bits)

theorem prepared_bits (w : Bits (5*b)) (x : Bits (5*b)) :
    let src := HistoryCNF.serialize (formula w)
    let labels := rawCircuit (5*b) src
    let m := (bits b).symm ((QuantumCoolingPermutation.run labels (x,fun _=>false)).1)
    graphCost w m=0 ∧ labels.length+gateCount b≤20*b ∧
      ∀ j, PairHiddenQuantumCircuit.encode m j = PairHiddenQuantumTensor.ket ((bits b).symm w) j := by
  obtain ⟨correct,bill⟩ := clean_circuit w x
  dsimp only
  rw [correct]
  refine ⟨(graph_zero _ _).mpr rfl, ?_, fun j => PairHiddenQuantumCircuit.encoded _ j⟩
  rw [PairHiddenQuantumCircuit.gates]
  omega

theorem bath_density (w : Bits (5*b)) (d : ℕ) (pos : 0<d) :
    let sampled : Label b → ℂ := fun m => (probability w (bits b m) d : ℂ)
    let ideal : Label b → ℂ := fun m =>
      (((fugacity d)^(graphCost w m) / Gibbs.partition (graphCost w) (fugacity d) : ℚ) : ℂ)
    rotate b (Matrix.diagonal sampled)=mix ideal := by
  dsimp only
  rw [PairHiddenQuantumCircuit.rotate_diagonal]
  apply congrArg (fun p : Label b → ℂ => mix p)
  funext m
  rw [exact_bath _ _ _ pos,graph_partition,partition]
  rfl

theorem hundred_circuit (w : Bits 100) (x : Bits 100) :
    let labels := rawCircuit 100 (HistoryCNF.serialize (formula w))
    let m := (bits 20).symm ((QuantumCoolingPermutation.run labels (x,fun _=>false)).1)
    graphCost w m=0 ∧ labels.length + gateCount 20 ≤400 := by
  obtain ⟨zero,size,_⟩ := prepared_bits (b:=20) w x
  exact ⟨zero,size⟩

end PhysicalPnp.QuantumCoolingPinned
