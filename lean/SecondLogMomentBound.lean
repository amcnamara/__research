import Mathlib.Tactic

namespace SecondLogMomentBound

/-- Compare the quadratic dual test with a trial norm. -/
theorem dual {a b c : ℝ} (test : a^2 + b^2 ≤ 2 * a * c) :
    (a - c)^2 + b^2 ≤ c^2 := by
  linarith

/-- The deficit is uniform even when the moment gap a is tiny. -/
theorem deficit {a w b z δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hd : 0 ≤ δ)
    (h : a * (w^2 + b^2) ≤ 2*z*w + δ) :
    b * (a*b - z) ≤ δ := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    nlinarith [mul_nonneg hb hz]
  by_cases hgap : z ≤ a*b
  · apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left h ha.le, sq_nonneg (a*w-z),
      mul_nonneg (sub_nonneg.mpr hgap) hz]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hb
      (sub_nonpos.mpr (le_of_not_ge hgap))) hd

/-- A pointwise identity for the two integrations by parts.
The derivative of the boundary flux h' g - h g' takes this form. -/
theorem flux {h g h₂ g₂ κ : ℝ} (pole : 2*h₂ = h^2 + κ^2)
    (density : g₂ = h*g) :
    2*(h₂*g-h*g₂) = κ^2*g-h^2*g := by
  rw [density]
  linear_combination g * pole

end SecondLogMomentBound

#print axioms SecondLogMomentBound.dual
#print axioms SecondLogMomentBound.deficit
#print axioms SecondLogMomentBound.flux
