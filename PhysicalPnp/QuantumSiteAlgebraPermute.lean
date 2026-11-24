import PhysicalPnp.QuantumSiteAlgebra

/-! Any public permutation of two local symbols induces a norm-preserving
two-site gate. The gate and its inverse both belong to the same generated
site algebra, including when the permutation entangles a superposition. -/
namespace PhysicalPnp.QuantumSiteAlgebra

open QuantumSearchRegister (mode)
noncomputable section
variable {I Q : Type*} [DecidableEq I]

def writePair (i j : I) (x : I → Q) (p : Q × Q) : I → Q :=
  Function.update (Function.update x i p.1) j p.2

def pairWord (i j : I) (g : Q × Q ≃ Q × Q) (x : I → Q) : I → Q :=
  writePair i j x (g (x i,x j))

theorem pairWord_left {i j : I} (ne : i ≠ j) (g : Q × Q ≃ Q × Q) (x : I → Q) :
    pairWord i j g x i = (g (x i,x j)).1 := by
  simp [pairWord, writePair, Function.update_of_ne ne]

theorem pairWord_right (i j : I) (g : Q × Q ≃ Q × Q) (x : I → Q) :
    pairWord i j g x j = (g (x i,x j)).2 := by simp [pairWord,writePair]

theorem pairWord_away {i j k : I} (ki : k ≠ i) (kj : k ≠ j) (g : Q × Q ≃ Q × Q) (x : I → Q) :
    pairWord i j g x k = x k := by
  simp [pairWord,writePair,Function.update_of_ne ki,Function.update_of_ne kj]

theorem pairWord_inverse {i j : I} (ne : i ≠ j) (g : Q × Q ≃ Q × Q) (x : I → Q) :
    pairWord i j g.symm (pairWord i j g x) = x := by
  have read : (pairWord i j g x i,pairWord i j g x j) = g (x i,x j) :=
    Prod.ext (pairWord_left ne g x) (pairWord_right _ _ _ _)
  funext k
  by_cases ki : k=i
  · subst k; rw [pairWord_left ne, read, g.symm_apply_apply]
  · by_cases kj : k=j
    · subst k; rw [pairWord_right, read, g.symm_apply_apply]
    · rw [pairWord_away ki kj, pairWord_away ki kj]

def pairEquiv {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) : (I→Q) ≃ (I→Q) :=
  ⟨pairWord i j g, pairWord i j g.symm, pairWord_inverse ne g, pairWord_inverse ne g.symm⟩

variable [Fintype I] [Fintype Q]

def pairIso {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) : H I Q ≃ₗᵢ[ℂ] H I Q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pairEquiv ne g)

/-- Amplitudes transform contravariantly under a permutation of basis labels. -/
theorem pairIso_apply {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) (ψ : H I Q) (x : I→Q) :
    pairIso ne g ψ x = ψ (pairWord i j g.symm x) := rfl

def pairUnit {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) : (Op I Q)ˣ where
  val := (pairIso ne g).toLinearEquiv.toLinearMap
  inv := (pairIso ne g.symm).toLinearEquiv.toLinearMap
  val_inv := by
    apply LinearMap.ext
    intro ψ
    ext1 x
    change ψ (pairWord i j g (pairWord i j g.symm x)) = ψ x
    exact congrArg (fun y => ψ y) (pairWord_inverse ne g.symm x)
  inv_val := by
    apply LinearMap.ext
    intro ψ
    ext1 x
    change ψ (pairWord i j g.symm (pairWord i j g x)) = ψ x
    rw [pairWord_inverse ne g]

theorem pairUnit_norm {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) (ψ : H I Q) :
    ‖(pairUnit ne g : Op I Q) ψ‖ = ‖ψ‖ := (pairIso ne g).norm_map ψ

variable [DecidableEq Q]

def permMatrix (g : Q × Q ≃ Q × Q) : Matrix (Q×Q) (Q×Q) ℂ :=
  fun p q => if q = g.symm p then 1 else 0

theorem pairUnit_eq_twoSite {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) :
    (pairUnit ne g : Op I Q) = twoSite i j (permMatrix g) := by
  apply LinearMap.ext
  intro ψ
  ext1 x
  change pairIso ne g ψ x = _
  rw [pairIso_apply, twoSite_apply ne]
  simp [permMatrix, pairWord, writePair, ite_mul]

theorem pairUnit_mem (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i≠j) (g : Q × Q ≃ Q × Q) : (pairUnit ne g : Op I Q) ∈ algebra Q s := by
  rw [pairUnit_eq_twoSite]
  exact twoSite_mem s hi hj _

theorem pairUnit_inv_mem (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i≠j) (g : Q × Q ≃ Q × Q) : (↑(pairUnit ne g)⁻¹ : Op I Q) ∈ algebra Q s :=
  pairUnit_mem s hi hj ne g.symm

theorem pairUnit_mode {i j : I} (ne : i≠j) (g : Q × Q ≃ Q × Q) (x : I → Q) :
    (pairUnit ne g : Op I Q) (mode x) = mode (pairWord i j g x) := by
  ext1 y
  change mode x (pairWord i j g.symm y) = _
  have eq : pairWord i j g.symm y = x ↔ y = pairWord i j g x :=
    (pairEquiv ne g).symm.apply_eq_iff_eq_symm_apply
  simp [mode, EuclideanSpace.single_apply, eq]

end
end PhysicalPnp.QuantumSiteAlgebra
