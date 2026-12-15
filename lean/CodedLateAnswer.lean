import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace CodedLateAnswer

/-- The full correct-label projection and categorical alignment
contraction obey a joint quadratic upper bound. -/
theorem diagonal (a b t d : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (unit : a^2+b^2 = 1) (hd : 0 ≤ d) (bound : d ≤ b+t*a) :
    a^2+d^2 ≤ 1+2*t := by
  have h₁ : 2*a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  have h₂ : a^2 ≤ 1 := by nlinarith [sq_nonneg b]
  have h₃ : t*t*a^2 ≤ t := by
    have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht ht)
    nlinarith
  have h₄ := mul_self_le_mul_self hd bound
  linarith only [h₃, h₄, mul_le_mul_of_nonneg_left h₁ ht, unit]

/-- Distinct Walsh sectors are charged separately at the two endpoints. -/
theorem endpoint (x y z : ℝ) (h : z ≤ x*y) :
    2*z ≤ x^2+y^2 := by
  linarith only [h, sq_nonneg (x-y)]

/-- Counting a sequence of linear columns from the nonzero ones only
improves the naive independent-row expectation. -/
theorem nonzero (s z : ℝ) (hs : 1 < s) (hz : z ≤ 1) :
    1 - s/(2*(s-1)) * (1-z) ≤ (1+z)/2 := by
  have hpos : 0 < 2*(s-1) := by linarith
  rw [div_mul_eq_mul_div]
  have h : 1-(1+z)/2 ≤ s*(1-z)/(2*(s-1)) := by
    apply (le_div_iff₀ hpos).mpr
    linarith only [hz]
  linarith

#print axioms diagonal
#print axioms endpoint
#print axioms nonzero
end CodedLateAnswer
