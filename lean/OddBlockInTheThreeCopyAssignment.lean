import Mathlib

namespace OddBlockInTheThreeCopyAssignment

theorem idempotent {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (h : P.comp P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hinv : P.rangeRestrict.comp (LinearMap.range P).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    exact DFunLike.congr_fun h x
  calc
    _ = LinearMap.trace ℂ _ (P.rangeRestrict.comp (LinearMap.range P).subtype) :=
      LinearMap.trace_comp_comm' P.rangeRestrict (LinearMap.range P).subtype
    _ = _ := by rw [hinv, LinearMap.trace_id]

/-- No Hermiticity assumption is needed at this last step. -/
theorem parity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A*A = 1) (diag : ∀ i, A i i = 0) :
    Even (Fintype.card ι) := by
  let P := ((2:ℂ)⁻¹) • (1+A)
  have hsq : P * P = P := by
    have r : (1+A)*(1+A) = (2:ℂ) • (1+A) := by
      rw [add_mul, one_mul, mul_add, mul_one, h, two_smul]
      abel
    unfold P
    rw [smul_mul_assoc, mul_smul_comm, r, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  let f := Matrix.toLin' P
  have hf : f.comp f = f := by rw [show f = Matrix.toLin' P from rfl, ← Matrix.toLin'_mul, hsq]
  have H := idempotent f hf
  have htr : LinearMap.trace ℂ (ι → ℂ) f = Matrix.trace P := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' P)) = _
    rw [LinearMap.toMatrix'_toLin']
  have z : Matrix.trace A = 0 := by simp [Matrix.trace, Matrix.diag, diag]
  rw [htr] at H
  unfold P at H
  rw [Matrix.trace_smul, Matrix.trace_add, z,
    Matrix.trace_one, add_zero, smul_eq_mul] at H
  refine ⟨Module.finrank ℂ (LinearMap.range f), ?_⟩
  have H' : (Fintype.card ι : ℂ) = (Module.finrank ℂ (LinearMap.range f) : ℂ) +
       Module.finrank ℂ (LinearMap.range f) := by rw [← H]; ring
  exact_mod_cast H'

theorem subtree {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A*A = 1) (diag : ∀ i, A i i = 0)
    (s : ℕ) (hs : 0 < s) (size : Fintype.card ι = 8*s-1) : False := by
  obtain ⟨k, hk⟩ := parity A h diag
  omega

#print axioms idempotent
#print axioms parity
#print axioms subtree
end OddBlockInTheThreeCopyAssignment
