import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/- Prefixes of distinct eigenvalue words of the transposed multiplication
   tables. No commutativity is used. At each step the new factor preserves
   the chosen line and kills a competing one. -/
namespace IndependentBooleanBorderLeaves

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : J → V →ₗ[K] V) (v : I → V) (a : I → J → K)
    (h : ∀ i j, M j (v i) = a i j • v i)
    (sep : ∀ i k, i ≠ k → ∃ j, a i j ≠ a k j)

include h sep in
theorem isolate (i : I) (s : Finset I) :
    ∃ A : V →ₗ[K] V, A (v i) = v i ∧ ∀ k ∈ s, i ≠ k → A (v k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, rfl, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨A, ha, hz⟩ := ih
    by_cases e : i = k
    · subst k
      refine ⟨A, ha, ?_⟩
      intro l hl hne
      exact hz l ((Finset.mem_insert.mp hl).resolve_left (Ne.symm hne)) hne
    obtain ⟨j, hj⟩ := sep i k e
    let B : V →ₗ[K] V := (a i j - a k j)⁻¹ • (M j - a k j • LinearMap.id)
    have hb (l : I) : B (v l) =
        ((a i j - a k j)⁻¹ * (a l j - a k j)) • v l := by
      simp [B, h, sub_smul, mul_smul]
    refine ⟨A.comp B, ?_, ?_⟩
    · simp [hb, inv_mul_cancel₀ (sub_ne_zero.mpr hj), ha]
    intro l hl hne
    rcases Finset.mem_insert.mp hl with rfl|hm
    · simp [hb]
    · simp [hb, hz l hm hne]

include h sep in
theorem independent [Fintype I] (nz : ∀ i, v i ≠ 0) : LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  obtain ⟨A, ha, hz⟩ := isolate M v a h sep i Finset.univ
  have diag (l : I) : A (v l) = if l = i then v i else 0 := by
    split
    · next he => exact he.symm ▸ ha
    · next he => exact hz l (Finset.mem_univ _) (Ne.symm he)
  have hi : w i • v i = 0 := by
    simpa [map_sum, diag] using congrArg A hw
  exact (smul_eq_zero.mp hi).resolve_right (nz i)

include h sep in
theorem width [Fintype I] [Module.Finite K V] (nz : ∀ i, v i ≠ 0) :
    Fintype.card I ≤ Module.finrank K V :=
  (independent M v a h sep nz).fintype_card_le_finrank

#print axioms isolate
#print axioms independent
#print axioms width

end IndependentBooleanBorderLeaves
