import PhysicalPnp.PairHiddenQuantumSATHermitian
import PhysicalPnp.PairQuantumRawLayout

/-! The raw binary SAT board becomes a commuting Hermitian Hamiltonian,
with at most four unused qubits in the last block. The terms are described
by the public signed clauses and the fixed pentagon wiring. -/
namespace PhysicalPnp.PairHiddenQuantumSAT
open PairQuantumRawLayout (blocks formula)
open ClauseParityFixedInput (spinCount)

theorem raw (w : Word) : HistoryCNF.BinarySAT w ↔
    ∃ψ : State (blocks (spinCount w.length)),ψ≠0 ∧ hamiltonian (formula w) ψ=0 :=
  (PairQuantumRawLayout.sat w).trans (zero_eigenvalue_iff _).symm

theorem raw_resources (w : Word) :
    (formula w).length=18*(w.length+1) ∧
    Fintype.card (Site (blocks (spinCount w.length)))≤2*(w.length+1)+4 ∧
    ∀c∈formula w,∃S : Finset (Site (blocks (spinCount w.length))),S.card≤9 ∧ row c∈localOps S := by
  have counts := PairQuantumRawLayout.resources w
  exact ⟨counts.1,counts.2,fun c mem=>nine_local c (PairQuantumRawLayout.width_three w c mem)⟩

theorem raw_gap (w : Word) (no : ¬HistoryCNF.BinarySAT w) (z : ℂ) (ψ : State (blocks (spinCount w.length)))
    (nz : ψ≠0) (eigen : hamiltonian (formula w) ψ=z • ψ) : ∃k : ℕ,1≤k ∧ z=(k:ℂ) := by
  obtain ⟨m,h⟩ := (eigenvalue_iff _ _).mp ⟨ψ,nz,eigen⟩
  refine ⟨_,?_,h.symm⟩
  apply Nat.one_le_iff_ne_zero.mpr
  intro zero
  exact no ((PairQuantumRawLayout.sat w).mpr ⟨value m,(HotReadout.violations_zero ..).mp zero⟩)

end PhysicalPnp.PairHiddenQuantumSAT
