import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! The Gram correction on an oriented pair and the inclusion bound. -/
open Finset
namespace MatchedExposure

variable {I J U : Type*} [Fintype I] [Fintype J] [Fintype U]

theorem exactMean (w : U → ℝ) (f : U → I → ℝ) (b μ : I → ℝ)
    (solve : ∀ i, (∑ j, b j * ∑ u, w u * f u i * f u j) =
                  μ i - ∑ u, w u * f u i) (i : I) :
    ∑ u, w u * f u i * (1 + ∑ j, b j * f u j) = μ i := by
  simp only [mul_add, mul_one, mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun u j => w u * f u i * (b j * f u j))]
  have term (j : I) : (∑ u, w u * f u i * (b j * f u j)) =
                     b j * ∑ u, w u * f u i * f u j := by
    rw [mul_sum]
    simp only [mul_left_comm (b j)]
  simp_rw [term]
  rw [solve, add_sub_cancel]

theorem lower (g : ℝ) (z : I → ℝ) (a : J → ℝ) (R : J → I → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    g * (∑ i, z i ^ 2) ≤
      g * (∑ i, z i ^ 2) + ∑ j, a j *
        ∑ i, ∑ l, (R j i * z i) * (R j l * z l) := by
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j _
  apply mul_nonneg (ha j)
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

#print axioms exactMean
#print axioms lower
end MatchedExposure
