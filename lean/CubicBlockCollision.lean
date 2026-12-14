import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace CubicBlockCollision
open Finset

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- A suffix with zero acceptance contributes zero. The double draw uses
    conditional prefix sums, not individual hidden choices. -/
theorem common (q : σ → ℝ) (a : σ → ι → ℝ) (μ : ℝ)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hm : 0 ≤ μ)
    (ha : ∀ j i, 0 ≤ a j i) (cap : ∀ j i, a j i ≤ μ) :
    (∑ j, q j * ((∑ i, a j i ^ 2) / ∑ i, a j i)) ≤ μ := by
  calc
    _ ≤ ∑ j, q j * μ := by
      refine sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hq j))
      rcases (sum_nonneg (s := univ) (f := a j) (fun i _ => ha j i)).eq_or_lt with h | h
      · rw [← h, div_zero]
        exact hm
      rw [div_le_iff₀ h, mul_sum]
      exact sum_le_sum (fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (cap j i) (ha j i))
    _ = μ := by rw [← sum_mul, hq1, one_mul]

/-- Average mismatch probability for two conditionally independent bits. -/
theorem mismatch (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    let a := ∑ i, w i * t i
    (∑ i, w i * (2 * t i * (1 - t i))) ≤ 2 * a * (1 - a) := by
  intro a
  calc
    _ ≤ ∑ i, (w i * (2 * a^2) + (w i * t i) * (2 - 4*a)) := by
      refine sum_le_sum (fun i _ => ?_)
      nlinarith [mul_nonneg (hw i) (sq_nonneg (t i - a))]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, total]
      change 1 * (2 * a^2) + a * _ = _
      ring

#print axioms common
#print axioms mismatch
end CubicBlockCollision
