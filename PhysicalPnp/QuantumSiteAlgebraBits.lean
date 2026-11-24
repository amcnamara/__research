import PhysicalPnp.QuantumSiteAlgebra

/-! A computational basis measurement and an isometric bit flip supported
on exactly one site of the tensor register. -/
namespace PhysicalPnp.QuantumSiteAlgebra

open QuantumSearchRegister (mode mode_norm)
open scoped InnerProductSpace
noncomputable section
variable {I Q : Type*} [DecidableEq I] [Fintype Q] [DecidableEq Q]

def projector (i : I) (q : Q) : Op I Q := matrixUnit i q q

theorem projector_mem (s : Finset I) {i : I} (hi : i ∈ s) (q : Q) : projector i q ∈ algebra Q s :=
  site_mem s hi _

theorem projector_apply (i : I) (q : Q) (ψ : H I Q) (x : I → Q) :
    projector i q ψ x = if x i = q then ψ x else 0 := by
  rw [projector, matrixUnit_apply]
  by_cases eq : x i = q
  · rw [← eq, Function.update_eq_self]
  · simp [eq]

theorem projector_square (i : I) (q : Q) : projector i q * projector i q = projector i q := by
  apply LinearMap.ext
  intro ψ
  ext1 x
  by_cases eq : x i=q <;> simp [Module.End.mul_apply, projector_apply, eq]

def flipWord (i : I) (x : I → Bool) : I → Bool := Function.update x i (!(x i))

theorem flipWord_twice (i : I) (x : I → Bool) : flipWord i (flipWord i x) = x := by
  simp [flipWord, Function.update_eq_self]

def flipEquiv (i : I) : (I → Bool) ≃ (I → Bool) :=
  ⟨flipWord i, flipWord i, flipWord_twice i, flipWord_twice i⟩

def bitFlip (i : I) : Op I Bool :=
  site i (fun a b => if b = !a then (1:ℂ) else 0)

theorem bitFlip_apply (i : I) (ψ : H I Bool) (x : I → Bool) :
    bitFlip i ψ x = ψ (flipWord i x) := by
  rw [bitFlip, site_apply]
  simp [ite_mul, flipWord]

theorem bitFlip_mem (s : Finset I) {i : I} (hi : i ∈ s) : bitFlip i ∈ algebra Bool s := site_mem s hi _

theorem bitFlip_twice (i : I) (ψ : H I Bool) : bitFlip i (bitFlip i ψ) = ψ := by
  ext1 x
  rw [bitFlip_apply, bitFlip_apply, flipWord_twice]

variable [Fintype I]

def bitFlip_iso (i : I) : H I Bool ≃ₗᵢ[ℂ] H I Bool :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flipEquiv i)

theorem bitFlip_iso_apply (i : I) (ψ : H I Bool) : bitFlip_iso i ψ = bitFlip i ψ := by
  ext1 x
  exact (bitFlip_apply i ψ x).symm

theorem bitFlip_norm (i : I) (ψ : H I Bool) : ‖bitFlip i ψ‖ = ‖ψ‖ :=
  (bitFlip_iso_apply i ψ) ▸ (bitFlip_iso i).norm_map ψ

theorem flip_mode (i : I) (x : I → Bool) : bitFlip i (mode x) = mode (flipWord i x) := by
  ext1 y
  rw [bitFlip_apply]
  have same : flipWord i y=x ↔ y=flipWord i x := (flipEquiv i).apply_eq_iff_eq_symm_apply
  simp [mode, EuclideanSpace.single_apply, same]

theorem projector_mode (i : I) (q : Q) (x : I → Q) :
    projector i q (mode x) = if x i=q then mode x else 0 := by
  ext1 y
  rw [projector_apply]
  by_cases h : x i=q <;> by_cases eq : y=x <;> simp [mode, EuclideanSpace.single_apply, eq, h]

theorem measured_basis (i : I) (q : Q) (x : I → Q) :
    ‖projector i q (mode x)‖^2 = if x i=q then (1:ℝ) else 0 := by
  rw [projector_mode]
  by_cases h : x i=q <;> simp [h, mode_norm]

theorem expected_basis (i : I) (q : Q) (x : I → Q) :
    ⟪mode x, projector i q (mode x)⟫_ℂ = if x i=q then (1:ℂ) else 0 := by
  rw [projector_mode]
  by_cases h : x i=q <;> simp [h, inner_self_eq_norm_sq_to_K, mode_norm]

end
end PhysicalPnp.QuantumSiteAlgebra
