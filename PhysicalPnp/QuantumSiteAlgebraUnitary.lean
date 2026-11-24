import PhysicalPnp.QuantumSiteAlgebraPermute
import PhysicalPnp.QuantumSearchRegisterFour
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The two-site expansion is a uniform matrix representation on each
fixed exterior configuration. Arbitrary complex unitaries on the pair
therefore act isometrically on the whole register, and both directions
of the gate belong to the local algebra. -/
namespace PhysicalPnp.QuantumSiteAlgebra

open scoped InnerProductSpace Matrix
open private rows rows_apply from PhysicalPnp.QuantumSearchRegisterFour
noncomputable section
variable {I Q : Type*} [DecidableEq I]

private abbrev Outside (i j : I) := {k : I // k≠i ∧ k≠j}

private def arrange {i j : I} (ne : i≠j) : ((Outside i j → Q) × (Q×Q)) ≃ (I→Q) where
  toFun p k := if hi : k=i then p.2.1 else if hj : k=j then p.2.2 else p.1 ⟨k,hi,hj⟩
  invFun x := (fun k => x k.1, (x i,x j))
  left_inv p := by
    apply Prod.ext
    · funext k
      simp [k.property.1,k.property.2]
    · simp [Ne.symm ne]
  right_inv x := by
    funext k
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp [hi,hj,Ne.symm ne]

private theorem arrange_read {i j : I} (ne : i≠j) (w : Outside i j → Q) (p : Q×Q) :
    (arrange ne (w,p) i,arrange ne (w,p) j) = p := by
  simp [arrange,Ne.symm ne]

private theorem arrange_replace {i j : I} (ne : i≠j) (w : Outside i j → Q) (p q : Q×Q) :
    Function.update (Function.update (arrange ne (w,p)) i q.1) j q.2 = arrange ne (w,q) := by
  funext k
  by_cases hi : k=i
  · subst k; simp [arrange,Function.update_of_ne ne]
  · by_cases hj : k=j
    · subst k; simp [arrange,Ne.symm ne]
    · simp [arrange,hi,hj,Function.update_of_ne]

variable [Fintype I] [Fintype Q] [DecidableEq Q]

private theorem row_action {i j : I} (ne : i≠j) (M : Matrix (Q×Q) (Q×Q) ℂ) (ψ : H I Q)
    (w : Outside i j → Q) :
    rows (arrange (Q:=Q) ne) (twoSite i j M ψ) w =
      Matrix.toEuclideanLin M (rows (arrange (Q:=Q) ne) ψ w) := by
  ext1 p
  rw [rows_apply, twoSite_apply ne, arrange_read]
  change (∑ q : Q×Q, M p q * ψ (Function.update (Function.update (arrange ne (w,p)) i q.1) j q.2)) =
    ∑ q : Q×Q, M p q * ψ (arrange ne (w,q))
  exact Finset.sum_congr rfl (fun q _ =>
    congrArg (fun y : I → Q => M p q * ψ y) (arrange_replace ne w p q))

private theorem matrix_comp {P : Type*} [Fintype P] [DecidableEq P] (M N : Matrix P P ℂ)
    (ψ : EuclideanSpace ℂ P) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin N ψ) = Matrix.toEuclideanLin (M*N) ψ := by
  ext1 p
  change (M *ᵥ (N *ᵥ (ψ : P→ℂ))) p = ((M*N) *ᵥ (ψ : P→ℂ)) p
  rw [Matrix.mulVec_mulVec]

private theorem matrix_one {P : Type*} [Fintype P] [DecidableEq P] (ψ : EuclideanSpace ℂ P) :
    Matrix.toEuclideanLin (1 : Matrix P P ℂ) ψ = ψ := by
  ext1 p
  change ((1 : Matrix P P ℂ) *ᵥ (ψ : P→ℂ)) p = ψ p
  rw [Matrix.one_mulVec]

theorem twoSite_one {i j : I} (ne : i≠j) : twoSite i j (1 : Matrix (Q×Q) (Q×Q) ℂ) = 1 := by
  apply LinearMap.ext
  intro ψ
  apply (rows (arrange (Q:=Q) ne)).injective
  ext1 w
  rw [row_action, matrix_one]
  rfl

theorem twoSite_mul {i j : I} (ne : i≠j) (M N : Matrix (Q×Q) (Q×Q) ℂ) :
    twoSite i j (M*N) = twoSite i j M * twoSite i j N := by
  apply LinearMap.ext
  intro ψ
  apply (rows (arrange (Q:=Q) ne)).injective
  ext1 w
  rw [Module.End.mul_apply, row_action, row_action, row_action, matrix_comp]

private theorem matrix_norm {P : Type*} [Fintype P] [DecidableEq P] (U : Matrix.unitaryGroup P ℂ)
    (ψ : EuclideanSpace ℂ P) : ‖Matrix.toEuclideanLin (U : Matrix P P ℂ) ψ‖ = ‖ψ‖ := by
  let L := Matrix.toEuclideanLin (U : Matrix P P ℂ)
  have isom (x y : EuclideanSpace ℂ P) : ⟪L x,L y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right]
    dsimp only [L]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, matrix_comp]
    have cancel : (U : Matrix P P ℂ).conjTranspose * U = 1 := U.property.1
    rw [cancel, matrix_one]
  exact (L.isometryOfInner isom).norm_map ψ

theorem twoSite_norm {i j : I} (ne : i≠j) (U : Matrix.unitaryGroup (Q×Q) ℂ) (ψ : H I Q) :
    ‖twoSite i j (U : Matrix (Q×Q) (Q×Q) ℂ) ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (rows (arrange (Q:=Q) ne)).norm_map (twoSite i j _ ψ), ← (rows (arrange (Q:=Q) ne)).norm_map ψ,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun w _ => by rw [row_action, matrix_norm])

/-- The physical unit of the whole tensor register associated with a two-site unitary matrix. -/
def matrixUnitary {i j : I} (ne : i≠j) (U : Matrix.unitaryGroup (Q×Q) ℂ) : (Op I Q)ˣ where
  val := twoSite i j (U : Matrix (Q×Q) (Q×Q) ℂ)
  inv := twoSite i j (star (U : Matrix (Q×Q) (Q×Q) ℂ))
  val_inv := by rw [← twoSite_mul ne, U.property.2, twoSite_one ne]
  inv_val := by rw [← twoSite_mul ne, U.property.1, twoSite_one ne]

theorem matrixUnitary_mem (s : Finset I) {i j : I} (hi : i∈s) (hj : j∈s)
    (ne : i≠j) (U : Matrix.unitaryGroup (Q×Q) ℂ) : (matrixUnitary ne U : Op I Q) ∈ algebra Q s :=
  twoSite_mem s hi hj _

theorem matrixUnitary_inv_mem (s : Finset I) {i j : I} (hi : i∈s) (hj : j∈s)
    (ne : i≠j) (U : Matrix.unitaryGroup (Q×Q) ℂ) : (↑(matrixUnitary ne U)⁻¹ : Op I Q) ∈ algebra Q s :=
  twoSite_mem s hi hj _

end
end PhysicalPnp.QuantumSiteAlgebra
