import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace NoisyDirectionOverlap
open Finset
variable {ι : Type*}

/-- The scaled all-witness contribution is the only odd summand. -/
theorem distinctTop (s : Finset ι) (j : ι) (hj : j ∈ s) (a : ι → ℤ)
    (h : ¬ (2 : ℤ) ∣ a j) (rest : ∀ i ∈ s, i ≠ j → (2 : ℤ) ∣ a i) :
    ¬ (2 : ℤ) ∣ ∑ i ∈ s, a i := by
  classical
  rw [← s.sum_erase_add _ hj]
  have even : (2 : ℤ) ∣ ∑ i ∈ s.erase j, a i := by
    exact dvd_sum fun i hi => rest i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  intro both
  exact h ((dvd_add_right even).mp both)

/-- On discarded indices g is the verifier transform, f the reply transform. -/
theorem discarded (s : Finset ι) (g f : ι → ℝ) (d B : ℝ)
    (hd : 0 ≤ d) (small : ∀ i ∈ s, |g i| ≤ d)
    (l1 : ∑ i ∈ s, |g i| ≤ B) (l2 : ∑ i ∈ s, f i ^ 2 ≤ 1) :
    (∑ i ∈ s, g i * f i) ^ 2 ≤ d * B := by
  have bound : ∑ i ∈ s, g i ^ 2 ≤ d * B := by
    calc
      _ ≤ ∑ i ∈ s, d * |g i| := by
        refine sum_le_sum fun i hi => ?_
        rw [← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (small i hi) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left l1 hd
  apply (sum_mul_sq_le_sq_mul_sq s g f).trans
  have nonneg : 0 ≤ ∑ i ∈ s, g i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  exact (mul_le_of_le_one_right nonneg l2).trans bound

#print axioms distinctTop
#print axioms discarded
end NoisyDirectionOverlap
