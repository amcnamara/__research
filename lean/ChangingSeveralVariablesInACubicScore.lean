import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CubicPivotLoss

open Finset

/-- For Walsh monomial i write a i for its signed value at the base,
k i for the number of changed variables in its support. -/
theorem residual {ι : Type*} (F : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (order : ∀ i ∈ F, k i ≤ 3) :
    ((∑ i ∈ F, (1 - (-1 : ℝ) ^ k i) * a i) -
     (∑ i ∈ F, 2 * (k i : ℝ) * a i)) ^ 2 ≤
    16 * ((F.filter fun i => 2 ≤ k i).card : ℝ) * ∑ i ∈ F, a i ^ 2 := by
  let T := F.filter fun i => 2 ≤ k i
  have correction :
      (∑ i ∈ F, (1 - (-1 : ℝ) ^ k i) * a i) -
       (∑ i ∈ F, 2 * (k i : ℝ) * a i) = -4 * ∑ i ∈ T, a i := by
    unfold T
    rw [← sum_sub_distrib, sum_filter, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have cases : k i = 0 ∨ k i = 1 ∨ k i = 2 ∨ k i = 3 := by
      have := order i hi
      omega
    rcases cases with h | h | h | h <;> rw [h] <;> norm_num
    ring
  have bound := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at bound
  have le : (∑ i ∈ T, a i ^ 2) ≤ ∑ i ∈ F, a i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg (a i)
  rw [correction, mul_pow]
  norm_num
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (bound.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg T.card))) (by norm_num)

#print axioms residual

end CubicPivotLoss
