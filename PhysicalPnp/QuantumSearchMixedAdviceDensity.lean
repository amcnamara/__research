import PhysicalPnp.QuantumSearchMixedAdvice
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Density operators for a fixed physical advice register. A final address
measurement pulls back to the Gram matrix E of the projected input modes.
Its Born probability Re tr(ρ E) agrees for all ensemble preparations of ρ.
For the ensemble description of density operators see Hughston, Jozsa and
Wootters, *Physics Letters A* 183 (1993), 14–18,
https://doi.org/10.1016/0375-9601(93)90880-9. -/
namespace PhysicalPnp.QuantumSearchMixedAdvice

open QuantumSearchRegister (Memory Device finalState mode mode_norm)
open scoped InnerProductSpace ComplexOrder

noncomputable section
variable {A X J K : Type*} [Fintype A] [Fintype J] [Fintype X] [DecidableEq A] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Density (A : Type*) [Fintype A] where
  op : Matrix A A ℂ
  positive : op.PosSemidef
  trace_one : op.trace = 1

def outer (z : Memory A) : Matrix A A ℂ := fun a b => z a * star (z b)

def matrix (s : Ensemble A J) : Matrix A A ℂ := ∑ j, (s.weight j : ℂ) • outer (s.ket j)

def gram (L : Memory A →ₗ[ℂ] K) : Matrix A A ℂ :=
  fun a b => ⟪L (mode a),L (mode b)⟫_ℂ

/-- The work register is retained wherever the output address equals i. -/
def readMap (d : Device A X K) (t : ℕ) (i : X) : Memory A →ₗ[ℂ] K :=
  (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : X => K) i).comp (finalState d t i)

/-- The Born probability of returning the marked address, computed from the matrix alone. -/
def born (d : Device A X K) (ρ : Matrix A A ℂ) (t : ℕ) (i : X) : ℝ :=
  (ρ * gram (readMap d t i)).trace.re

theorem trace_outer (L : Memory A →ₗ[ℂ] K) (z : Memory A) :
    (outer z * gram L).trace = ((‖L z‖^2 : ℝ) : ℂ) := by
  have expansion : (∑ a, z a • L (mode a)) = L z := by
    simpa only [map_sum, map_smul] using congrArg L (QuantumSearchRegister.expand z)
  calc
    _ = ∑ a, ∑ b, z a * star (z b) * ⟪L (mode b),L (mode a)⟫_ℂ := rfl
    _ = ⟪∑ b, z b • L (mode b), ∑ a, z a • L (mode a)⟫_ℂ := by
      rw [inner_sum]
      simp_rw [sum_inner, inner_smul_left, inner_smul_right]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
        rw [starRingEnd_apply]; ring))
    _ = _ := by rw [expansion, inner_self_eq_norm_sq_to_K]; norm_cast

theorem born_ensemble (d : Device A X K) (s : Ensemble A J) (t : ℕ) (i : X) :
    born d (matrix s) t i = success d s t i := by
  unfold born matrix success
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, Matrix.trace_smul, trace_outer, smul_eq_mul, ← Complex.ofReal_mul]
  rfl

theorem preparation_independent {J' : Type*} [Fintype J'] (d : Device A X K)
    (s : Ensemble A J) (s' : Ensemble A J') (same : matrix s = matrix s') (t : ℕ) (i : X) :
    success d s t i = success d s' t i := by
  rw [← born_ensemble, same, born_ensemble]

private theorem eigen_mass (ρ : Density A) : (∑ a, ρ.positive.1.eigenvalues a) = 1 := by
  let U : Matrix A A ℂ := ρ.positive.1.eigenvectorUnitary
  let D : Matrix A A ℂ := Matrix.diagonal (fun j => (ρ.positive.1.eigenvalues j : ℂ))
  have spec : ρ.op = U * D * star U := ρ.positive.1.spectral_theorem
  have tr := congrArg (fun M : Matrix A A ℂ => M.trace) spec
  change ρ.op.trace = (U * D * star U).trace at tr
  have uu : star U * U = 1 := ρ.positive.1.eigenvectorUnitary.property.1
  rw [Matrix.trace_mul_cycle, uu, one_mul, ρ.trace_one] at tr
  change (1:ℂ) = (Matrix.diagonal (fun j => (ρ.positive.1.eigenvalues j : ℂ))).trace at tr
  rw [Matrix.trace_diagonal] at tr
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_sum, Function.comp_apply] using tr.symm

def spectral (ρ : Density A) : Ensemble A A where
  weight := ρ.positive.1.eigenvalues
  nonneg := ρ.positive.eigenvalues_nonneg
  mass := eigen_mass ρ
  ket := ρ.positive.1.eigenvectorBasis
  unit := ρ.positive.1.eigenvectorBasis.orthonormal.1

/-- Every finite positive trace-one matrix has a preparation on the same input register. -/
theorem spectral_matrix (ρ : Density A) : matrix (spectral ρ) = ρ.op := by
  ext a b
  let h := ρ.positive.1
  let U : Matrix A A ℂ := h.eigenvectorUnitary
  let D : Matrix A A ℂ := Matrix.diagonal (fun j => (h.eigenvalues j : ℂ))
  calc
    _ = ∑ j, (h.eigenvalues j : ℂ) * (h.eigenvectorBasis j a * star (h.eigenvectorBasis j b)) := by
      simp [matrix, spectral, Matrix.sum_apply, outer, h]
    _ = (U * D * star U) a b := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [U,D]
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      change (h.eigenvalues j : ℂ) * (h.eigenvectorBasis j a * star (h.eigenvectorBasis j b)) =
        h.eigenvectorBasis j a * (h.eigenvalues j : ℂ) * star (h.eigenvectorBasis j b)
      ring
    _ = _ := congrArg (fun M : Matrix A A ℂ => M a b) h.spectral_theorem.symm

theorem born_spectral (d : Device A X K) (ρ : Density A) (t : ℕ) (i : X) :
    born d ρ.op t i = success d (spectral ρ) t i := by
  rw [← born_ensemble, spectral_matrix]

theorem density_dimension (d : Device A X K) (ρ : X → Density A) (t : ℕ) (p : ℝ)
    (works : ∀ i, p ≤ born d (ρ i).op t i) :
    p * (Fintype.card X : ℝ) ≤ (Fintype.card A : ℝ) * (2*(t:ℝ)+1)^2 :=
  dimension d (fun i => spectral (ρ i)) t p (fun i => (born_spectral d (ρ i) t i) ▸ works i)

theorem density_exact_dimension (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) : Fintype.card X ≤ 4 * Fintype.card A :=
  exact_dimension d (fun i => spectral (ρ i)) (fun i => (born_spectral d (ρ i) 1 i) ▸ perfect i)

omit [DecidableEq A] in
theorem trace_projector (z : Memory A) : (outer z).trace = ((‖z‖^2 : ℝ) : ℂ) := by
  calc
    _ = ∑ a, ((‖z a‖^2 : ℝ) : ℂ) := Finset.sum_congr rfl (fun a _ => by
      change z a * star (z a) = _
      rw [Complex.sq_norm]; exact Complex.mul_conj _)
    _ = _ := by rw [← Complex.ofReal_sum, ← PiLp.norm_sq_eq_of_L2]

omit [DecidableEq A] in
theorem matrix_positive (s : Ensemble A J) : (matrix s).PosSemidef := by
  let C : Matrix A J ℂ := fun a j => (Real.sqrt (s.weight j) : ℂ) * s.ket j a
  have eq : matrix s = C * C.conjTranspose := by
    ext a b
    rw [matrix, Matrix.sum_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (s.weight j : ℂ) * (s.ket j a * star (s.ket j b)) =
      ((Real.sqrt (s.weight j) : ℂ) * s.ket j a) * star ((Real.sqrt (s.weight j) : ℂ) * s.ket j b)
    have sq : (Real.sqrt (s.weight j) : ℂ)^2 = (s.weight j : ℂ) := by
      exact_mod_cast Real.sq_sqrt (s.nonneg j)
    calc
      _ = (Real.sqrt (s.weight j) : ℂ)^2 * (s.ket j a * star (s.ket j b)) :=
        congrArg (fun t : ℂ => t * (s.ket j a * star (s.ket j b))) sq.symm
      _ = _ := by simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  rw [eq]
  exact Matrix.posSemidef_self_mul_conjTranspose C

/-- Discarding the ensemble label produces a positive trace-one matrix on A. -/
def density (s : Ensemble A J) : Density A where
  op := matrix s
  positive := matrix_positive s
  trace_one := by
    simp only [matrix, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_projector, s.unit,
      one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum, s.mass]

theorem density_attainable (i : A × Fin 4) :
    born (QuantumSearchRegisterFour.device A) (density (single (mode i.1) (mode_norm _))).op 1 i = 1 :=
  (born_ensemble ..).trans (attainable i)

theorem density_hundred : ∃ d : Device (QuantumSearchAdvice.Bits 98) (QuantumSearchAdvice.Bits 100) ℂ,
    ∃ ρ : QuantumSearchAdvice.Bits 100 → Density (QuantumSearchAdvice.Bits 98),
    ∀ i, born d (ρ i).op 1 i = 1 := by
  refine ⟨QuantumSearchRegisterFour.binaryDevice 98,
    fun i => density (single (mode (QuantumSearchOne.leading i)) (mode_norm _)), ?_⟩
  intro i
  change born (QuantumSearchRegisterFour.binaryDevice 98)
    (matrix (single (mode (QuantumSearchOne.leading i)) (mode_norm _))) 1 i = 1
  rw [born_ensemble, single_success, QuantumSearchRegisterFour.binary_final]
  simp [mode, EuclideanSpace.single_apply]

end
end PhysicalPnp.QuantumSearchMixedAdvice
