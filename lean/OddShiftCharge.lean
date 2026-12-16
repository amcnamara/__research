import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Charges from triangular tests on the displacement quotient.
    The ambient space at a cell can be taken to be the span of its
    origin constraints in the quotient, with functionals restricted. -/
namespace OddShiftCharge
open Module Finset

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [LinearOrder I] [Fintype I]

/-- For a single cell, each contributing block kills the earlier
vectors and witnesses its own vector. -/
theorem triangular (v : I → V) (t : I → V →ₗ[F] F)
    (diag : ∀ i, t i (v i) ≠ 0)
    (kill : ∀ i j, j < i → t i (v j) = 0) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a h i
  by_contra ha
  let S := univ.filter (fun j => a j ≠ 0)
  have hn : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  let m := S.max' hn
  have hm : m ∈ S := max'_mem _ _
  have sum := congrArg (t m) h
  rw [map_sum, map_zero, sum_eq_single m] at sum
  · rw [map_smul, smul_eq_mul] at sum
    exact mul_ne_zero (mem_filter.mp hm).2 (diag m) sum
  · intro j hj ne
    by_cases az : a j = 0
    · simp [az]
    have hz : j ∈ S := mem_filter.mpr ⟨hj, az⟩
    have lt := lt_of_le_of_ne (le_max' S j hz) ne
    simp [kill m j lt]
  · simp

/-- The triangular tests may select different coefficient vectors
in different cells. A block contributing in at least s cells pays s
ranks in the total, independently of these choices. -/
theorem total {C : Type*} [Fintype C] (U : C → Submodule F V)
    [∀ c, FiniteDimensional F (U c)] (hits : C → Finset I)
    (v : ∀ c, (hits c) → (U c)) (t : ∀ c, (hits c) → (U c) →ₗ[F] F)
    (diag : ∀ c i, t c i (v c i) ≠ 0)
    (kill : ∀ c i j, j < i → t c i (v c j) = 0)
    (s : ℕ) (many : ∀ i, s ≤ ∑ c, if i ∈ hits c then 1 else 0) :
    Fintype.card I * s ≤ ∑ c, finrank F (U c) := by
  classical
  calc
    _ = ∑ _i : I, s := by simp
    _ ≤ ∑ i, ∑ c, if i ∈ hits c then 1 else 0 := sum_le_sum fun i _ => many i
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      have h := (triangular (v c) (t c) (diag c) (kill c)).fintype_card_le_finrank
      simpa using h

#print axioms triangular
#print axioms total
end OddShiftCharge
