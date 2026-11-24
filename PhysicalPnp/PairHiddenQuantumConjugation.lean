import PhysicalPnp.PairHiddenQuantumCircuit
import PhysicalPnp.PairHiddenQuantumThermalReadout
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The four-layer change of basis simultaneously diagonalizes every file
of a given register size, and converts the complete density matrix of a
classical Gibbs preparation into that of the quantum SAT preparation.
Reversing the same circuit returns the diagonal classical density matrix. -/

namespace PhysicalPnp.PairHiddenQuantumCircuit

open PairHiddenQuantumTensor (ket pure)
open PairHiddenQuantumCold (Labels blocks cost)

noncomputable def basisMatrix (b : ℕ) : Matrix (Labels b) (Labels b) ℂ :=
  fun x m => encode m x

noncomputable def basis (b : ℕ) : Matrix.unitaryGroup (Labels b) ℂ := by
  refine ⟨basisMatrix b, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  ext m n
  simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    basisMatrix,encoded,Matrix.one_apply] using PairHiddenQuantumTensor.ket_overlap m n

noncomputable def rotate (b : ℕ) (D : Matrix (Labels b) (Labels b) ℂ) :=
  basisMatrix b * D * star (basisMatrix b)

noncomputable def undo (b : ℕ) (R : Matrix (Labels b) (Labels b) ℂ) :=
  star (basisMatrix b) * R * basisMatrix b

theorem inverse (D : Matrix (Labels b) (Labels b) ℂ) : undo b (rotate b D)=D := by
  have left : star (basisMatrix b)*basisMatrix b=1 := (basis b).property.1
  rw [undo,rotate,←mul_assoc,←mul_assoc,left,one_mul,mul_assoc,left,mul_one]

/-- A weighted mixture of actual pure graph-state density matrices. -/
noncomputable def mix (p : Labels b → ℂ) : Matrix (Labels b) (Labels b) ℂ :=
  fun x y => ∑ m, p m*pure m x y

theorem rotate_diagonal (p : Labels b → ℂ) : rotate b (Matrix.diagonal p)=mix p := by
  ext x y
  rw [rotate,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,basisMatrix,encoded]
  change ket m x*p m*starRingEnd ℂ (ket m y)=p m*pure m x y
  rw [←PairHiddenQuantumTensor.ket_outer]
  ring

theorem read_mixture (p : Labels b → ℂ) : undo b (mix p)=Matrix.diagonal p := by
  rw [←rotate_diagonal,inverse]

/-- The actual Hermitian matrix of the public raw clause operator. -/
theorem raw_matrix (w : PhysicalPnp.Word) :
    PairHiddenQuantumSAT.entries (PairHiddenQuantumSAT.hamiltonian (PairQuantumRawLayout.formula w)) =
      rotate (blocks w) (Matrix.diagonal (fun m=>(cost w m : ℂ))) := by
  rw [rotate_diagonal]
  ext x y
  rw [PairHiddenQuantumSAT.matrix_formula _ _ (PairHiddenQuantumThermalReadout.eigen w) x y]
  simp only [mix,PairHiddenQuantumTensor.pure,PairHiddenQuantumSAT.graph,Finset.sum_div]
  exact Finset.sum_congr rfl (fun m _=>by ring)

def gibbsWeight (w : PhysicalPnp.Word) (q : ℚ) (m : Labels (blocks w)) : ℂ :=
  ((q^cost w m/Gibbs.partition (cost w) q : ℚ) : ℂ)

theorem raw_preparation (w : PhysicalPnp.Word) (q : ℚ) :
    rotate (blocks w) (Matrix.diagonal (gibbsWeight w q))=mix (gibbsWeight w q) ∧
    undo (blocks w) (mix (gibbsWeight w q))=Matrix.diagonal (gibbsWeight w q) :=
  ⟨rotate_diagonal _,read_mixture _⟩

end PhysicalPnp.PairHiddenQuantumCircuit
