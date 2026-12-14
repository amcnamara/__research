import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Finset.Max

/- First successful controls. Unlike OddSelectorLeaves.count, a later
   policy can succeed on an earlier boundary. Only the strict triangle
   forced by priority is zero. Restrict evaluations to the response span. -/
namespace FirstOrderedControls

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder I] [Fintype I]

theorem independent (p : I → V) (read : I → V →ₗ[K] K)
    (hit : ∀ i, read i (p i) ≠ 0)
    (prior : ∀ i j, j < i → read i (p j) = 0) :
    LinearIndependent K p := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw j
  by_contra hj
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  have hs : s.Nonempty := ⟨j, by simp [s, hj]⟩
  let i := s.max' hs
  have hi : w i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have h := congrArg (read i) hw
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_ne_zero hi (hit i)) h
  · intro l _ hl
    by_cases he : w l = 0
    · simp [he]
    have hm : l ∈ s := by simp [s, he]
    have lt : l < i := lt_of_le_of_ne (Finset.le_max' s l hm) hl
    simp [prior i l lt]
  · simp

theorem count [Module.Finite K V] (p : I → V) (read : I → V →ₗ[K] K)
    (hit : ∀ i, read i (p i) ≠ 0)
    (prior : ∀ i j, j < i → read i (p j) = 0) :
    Fintype.card I ≤ Module.finrank K V :=
  (independent p read hit prior).fintype_card_le_finrank

#print axioms independent
#print axioms count
end FirstOrderedControls
