import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace CountSignalScales
open Finset

/-- Separate two counts using the smaller false-positive bound. The four costs
    on square-root scale are the false positive, the long empty run
    and the two norm disturbances up to the same cap. -/
theorem separate (x y c u v : ℝ) (hx : 0 ≤ x) (h : x ≤ y + c + u + v)
    (hy : 8 * y^2 ≤ x^2) :
    x^2 ≤ 8 * (c^2 + u^2 + v^2) := by
  have h1 : x^2 ≤ (y + c + u + v)^2 := by nlinarith
  nlinarith [sq_nonneg (y-c), sq_nonneg (u-v), sq_nonneg (y+c-u-v)]

/-- Weighted triangle costs for overlapping caps. Applications take
    a = t^(-1/4), b = t^(1/4) sqrt(c_t) inside a cap, both zero outside.
    The column hypothesis is then a single geometric tail. -/
theorem combine {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a b : ι → κ → ℝ) (w k : ι → ℝ) (p : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (row : ∀ i ∈ s, ∑ j ∈ t, (a i j)^2 ≤ k i)
    (col : ∀ j ∈ t, ∑ i ∈ s, (w i * k i) * (b i j)^2 ≤ p j) :
    ∑ i ∈ s, w i * (∑ j ∈ t, a i j * b i j)^2 ≤ ∑ j ∈ t, p j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, (w i * k i) * (b i j)^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      apply (sum_mul_sq_le_sq_mul_sq t (a i) (b i)).trans
      exact mul_le_mul_of_nonneg_right (row i hi) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum col

#print axioms separate
#print axioms combine
end CountSignalScales
