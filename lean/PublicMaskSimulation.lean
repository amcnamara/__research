import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace PublicMaskSimulation
open Finset

/-- The diagonal block differs from the product of the means by a
positive outer product. x,X and y,Y refer to the same two coordinates. -/
theorem covariance (w x X y Y : ℝ) :
    w*x*y + (1-w)*X*Y = (w*x+(1-w)*X)*(w*y+(1-w)*Y) +
      w*(1-w)*(x-X)*(y-Y) := by ring

theorem hidden (w x y : ℝ) (gap : (1-w)*(x-y) = w) :
    (1-w)*x = w + (1-w)*y ∧ (1-w)*(x^2-y^2) - w = w*(x+y-1) := by
  constructor
  · linarith
  · linear_combination (x+y)*gap

/-- Blind guessing pays the second moment only on the residual arm. -/
theorem moment (k e : ℝ) :
    (1-k) + k*((1+e)^2 + (1-e)^2)/2 = 1 + k*e^2 := by ring

/-- The success test can be any joint measurement after a fixed history.
No independence of its binary responses on the different records is needed. -/
theorem price {ι : Type*} (s : Finset ι) (p L v : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    (∑ i ∈ s, p i * L i * v i)^2 ≤
      (∑ i ∈ s, p i * L i ^ 2) * ∑ i ∈ s, p i * v i := by
  have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => p i * L i * v i)
    (f := fun i => p i * L i^2 * v i)
    (g := fun i => p i * v i)
    (fun i hi => mul_nonneg (mul_nonneg (hp i hi) (sq_nonneg _)) (hv i hi).1)
    (fun i hi => mul_nonneg (hp i hi) (hv i hi).1)
    (fun _ _ => by ring)
  refine h.trans (mul_le_mul_of_nonneg_right (sum_le_sum fun i hi => ?_)
    (sum_nonneg fun i hi => mul_nonneg (hp i hi) (hv i hi).1))
  exact mul_le_of_le_one_right (mul_nonneg (hp i hi) (sq_nonneg _)) (hv i hi).2

#print axioms covariance
#print axioms hidden
#print axioms moment
#print axioms price
end PublicMaskSimulation
