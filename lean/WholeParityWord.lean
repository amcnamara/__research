import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace WholeParityWord

/-- The blank amplitude has norm one. With the warm output expressed
as target plus an orthogonal residual, twice the residual norm bounds
the distance from the actual unit vector to the target. -/
theorem cold (distanceSq residualSq inner : ℝ)
    (hd : 0 ≤ distanceSq)
    (overlap : distanceSq = 2*inner)
    (cauchy : inner^2 ≤ distanceSq * residualSq) :
    distanceSq ≤ 4*residualSq ∨ distanceSq = 0 := by
  rcases hd.eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  apply le_of_mul_le_mul_left _ h
  nlinarith [congrArg (fun x : ℝ => x^2) overlap]

/-- The channel and port errors together suffice for a gap of 7/8. -/
theorem converted (error gap : ℝ)
    (coldBound : error ≤ 4*(1/256+1/256))
    (score : 1-2*error ≤ gap) : (7:ℝ)/8 ≤ gap := by
  linarith

/-- One sign never calls. The best query-free gap b dominates the
probability a^2 of landing outside that sign's initial support. -/
theorem support (b beta a : ℝ)
    (h : 0 ≤ beta) (ha : 0 ≤ a) (leak : a^2 ≤ b)
    (gap : beta ≤ b+a) : beta^2 ≤ (1+beta)^2*b := by
  have hb : 0 ≤ b := (sq_nonneg a).trans leak
  by_cases he : beta ≤ b
  · nlinarith [mul_nonneg hb h, mul_nonneg hb (sq_nonneg beta)]
  have h₁ : (beta-b)^2 ≤ b := by nlinarith
  nlinarith [sq_nonneg b, mul_nonneg hb (sq_nonneg beta)]

#print axioms cold
#print axioms converted
#print axioms support
end WholeParityWord
