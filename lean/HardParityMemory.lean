import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HardParityMemory

def cost (x : ℝ) := (1-x^2)*(1+2*x)^2

/-- Nine times the squared bias when exactly one request can use the file. -/
theorem optimum (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (stationary : 4*t^2+t=2) :
    cost x ≤ cost t := by
  have hl : 1/2 ≤ t := by
    by_contra! hh
    nlinarith
  have hq : 0 ≤ 4*(x^2+2*t*x+3*t^2)+4*(x+2*t)-3 := by
    nlinarith [sq_nonneg x, sq_nonneg t, mul_nonneg ht hx]
  have eq : cost t - cost x =
      (t-x)^2*(4*(x^2+2*t*x+3*t^2)+4*(x+2*t)-3) +
      2*(x-t)*(1+2*t)*(4*t^2+t-2) := by
    unfold cost
    ring
  rw [stationary, sub_self, mul_zero, add_zero] at eq
  exact sub_nonneg.mp (by rw [eq]; exact mul_nonneg (sq_nonneg _) hq)

/-- A rational witness beats the exact no-query threshold. -/
theorem beats : (3 : ℝ) < cost (3/5) := by
  unfold cost
  norm_num

/-- Bounds on two Bloch vectors with known average axial coordinate. -/
theorem passive (p dist axial : ℝ) (coord : axial=2-4*p)
    (budget : axial^2 + dist^2 ≤ 4) : (dist/4)^2 ≤ p*(1-p) := by
  rw [coord] at budget
  linarith

/-- Jensen step once the squared spectral mean and the pretty-good
measurement budgets have been summed, including slack for the latter. -/
theorem memory (b v w z : ℝ) (hb : b^2 ≤ 2*v-w) (hv : v^2 ≤ w)
    (h : v ≤ z) (bounded : z ≤ 1) : b^2 ≤ 2*z-z^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-z-v by linarith)]

#print axioms optimum
#print axioms beats
#print axioms passive
#print axioms memory
end HardParityMemory
