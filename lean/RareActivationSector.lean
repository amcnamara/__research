import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace RareActivationSector

/-- Tangent remainder for a radial negative entropy on an equal-diagonal
section. The second off-diagonal may be complex and nonzero. -/
theorem radial (a b c d h1 h0 slope base : ℝ)
    (tangent : slope*((a^2+b^2)-(c^2+d^2)) ≤ h1-h0)
    (lower : base ≤ slope) :
    base*((a-c)^2+(b-d)^2) ≤
      h1-h0 - 2*slope*(c*(a-c)+d*(b-d)) := by
  linarith only [tangent, mul_le_mul_of_nonneg_right lower
    (add_nonneg (sq_nonneg (a-c)) (sq_nonneg (b-d)))]

/-- After comparing to a simulated file, the remaining contribution
forces a logarithmic loss or at least one of the two other budgets. -/
theorem covariance (beta b p gap loss information : ℝ)
    (positive : 0 ≤ beta)
    (cost : 0 ≤ loss)
    (decompose : beta ≤ b+p+gap)
    (free : b ≤ beta/4)
    (active : p ≤ beta/4)
    (price : loss*gap^2 ≤ 2*information) :
    beta^2*loss ≤ 8*information := by
  have h : beta^2 ≤ 4*gap^2 := by
    have : beta/2 ≤ gap := by linarith
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left h cost, price]

/-- Factor two for averaging the nonexceptional signed operators.
Every nonzero hidden word has either s/2 or s/2-1 eligible readings. -/
theorem scale (s a : ℝ) (positive : 1 < s) (weight : a ≤ s/2) :
    (2*(s-1)/s)*(a/(s-1)) ≤ 1 := by
  have h₁ : 0 < s := by linarith
  have h₂ : 0 < s-1 := by linarith
  rw [div_mul_div_comm]
  apply (div_le_iff₀ (mul_pos h₁ h₂)).mpr
  nlinarith [mul_le_mul_of_nonneg_left weight h₂.le]

#print axioms radial
#print axioms covariance
#print axioms scale
end RareActivationSector
