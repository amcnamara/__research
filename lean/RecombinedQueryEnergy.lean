import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecombinedQueryEnergy

/-- At a conversion step the exact query vector and the initial error
each have squared norm at most a. Bound the actual squared norm. -/
theorem cold (x y a : ℝ) (hx : x^2 ≤ a) (hy : y^2 ≤ a) :
    (x+y)^2 ≤ 4*a := by
  linarith only [hx, hy, sq_nonneg (x-y)]

/-- The response error from compressing a state conversion with no catalyst. -/
theorem score_error (x y e : ℝ) (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |x+y| ≤ 2*e := by
  have h := abs_add_le x y
  linarith

/-- Use a linear price on the active squared norm to control a one-sided
term. v is the square root of the active cost, u is the coefficient
before multiplication by four. -/
theorem price (u v b : ℝ) (hb : 0 < b) :
    4*u*v - b*v^2/2 ≤ 8*u^2/b := by
  apply (le_div_iff₀ hb).mpr
  linarith only [sq_nonneg (b*v-4*u)]

/-- With no input information, the overlap is at most the classical
fidelity, and it decreases by at most twice the geometric cost / A. -/
theorem geometric (A g d w : ℝ) (hA : 0 < A)
    (loss : 1-2*g/A ≤ w) (fidelity : w^2+d^2 ≤ 1) :
    A*d^2/4 ≤ g := by
  have h : d^2 ≤ 2*(1-w) := by linarith only [fidelity, sq_nonneg (w-1)]
  have hg : (1-w)*A ≤ 2*g := by
    apply (le_div_iff₀ hA).mp
    linarith only [loss]
  linarith only [hg, mul_le_mul_of_nonneg_left h hA.le]

#print axioms cold
#print axioms score_error
#print axioms price
#print axioms geometric
end RecombinedQueryEnergy
