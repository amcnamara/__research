import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport of measured word marginals at one move.
In the second statement u already contains the old report discount.
The new discount is 1-lam on each failed report. -/
namespace MovingPublicSwitches
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A coupling confined to allowed word moves charges even the
counterfactual probe at one instant in the unmonitored evolution. -/
theorem exposure (m : I → J → ℝ) (u p s : I → ℝ) (v t : J → ℝ) (B : ℝ)
    (pos : ∀ i j, 0 ≤ m i j)
    (rows : ∀ i, ∑ j, m i j = u i)
    (cols : ∀ j, ∑ i, m i j = v j)
    (step : ∀ i j, m i j ≠ 0 → t j ≤ s i + B*p i) :
    ∑ j, v j * t j ≤ (∑ i, u i * s i) + B * ∑ i, u i * p i := by
  simp_rw [← cols, sum_mul]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  calc
    _ ≤ ∑ j, m i j * (s i + B*p i) := by
      refine sum_le_sum (fun j _ => ?_)
      by_cases h : m i j = 0
      · simp only [h, zero_mul, le_refl]
      exact mul_le_mul_of_nonneg_left (step i j h) (pos i j)
    _ = _ := by rw [← sum_mul, rows]; ring

/-- Discounted flow. The outgoing mass per word is the old mass
times the expected discount on the fresh probe. This does not
require the word to have been actually measured. -/
theorem tilted (m : I → J → ℝ) (u p s : I → ℝ) (v t : J → ℝ)
    (B eta lam : ℝ) (scale : eta * B = lam) (he : 0 ≤ eta)
    (hu : ∀ i, 0 ≤ u i) (pos : ∀ i j, 0 ≤ m i j)
    (rows : ∀ i, ∑ j, m i j = u i * (1-lam*p i))
    (cols : ∀ j, ∑ i, m i j = v j)
    (step : ∀ i j, m i j ≠ 0 → t j ≤ s i + B*p i) :
    ∑ j, v j * Real.exp (eta*t j) ≤ ∑ i, u i * Real.exp (eta*s i) := by
  simp_rw [← cols, sum_mul]
  rw [sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  calc
    _ ≤ ∑ j, m i j * Real.exp (eta*(s i + B*p i)) := by
      refine sum_le_sum (fun j _ => ?_)
      by_cases h : m i j = 0
      · simp only [h, zero_mul, le_refl]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (step i j h) he)) (pos i j)
    _ ≤ u i * Real.exp (-(lam*p i)) * Real.exp (eta*(s i + B*p i)) := by
      rw [← sum_mul, rows]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (hu i)
      linarith [Real.add_one_le_exp (-(lam*p i))]
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, ← scale]
      congr 2
      ring

#print axioms MovingPublicSwitches.exposure
#print axioms MovingPublicSwitches.tilted

end MovingPublicSwitches
