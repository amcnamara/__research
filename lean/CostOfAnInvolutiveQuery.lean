import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace TiltedCall

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E] [NormOneClass E]

theorem square {F : E} {u : ℝ} (inv : F * F = 1)
    (skew : ‖F - star F‖ ≤ 2*u) : ‖F‖^2 ≤ 1 + 2*u*‖F‖ := by
  have h : star F * F = 1 + (star F - F) * F := by
    rw [sub_mul, inv, add_sub_cancel]
  calc
    ‖F‖^2 = ‖star F * F‖ := by rw [CStarRing.norm_star_mul_self, sq]
    _ ≤ ‖(1:E)‖ + ‖star F - F‖ * ‖F‖ := by
      rw [h]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ 1 + 2*u*‖F‖ := by
      rw [norm_one, norm_sub_rev]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right skew (norm_nonneg F))

theorem root {F : E} {u : ℝ} (inv : F * F = 1)
    (skew : ‖F - star F‖ ≤ 2*u) : ‖F‖ ≤ u + Real.sqrt (1+u^2) := by
  have h := square inv skew
  have hs : (‖F‖-u)^2 ≤ 1+u^2 := by nlinarith
  linarith [Real.le_sqrt_of_sq_le hs]

/-- At the common scale √392/9 and exp(s)=3/2 the tilted
    call and its undo multiply the cost by less than 35/24. -/
theorem finite {F : E} {u : ℝ} (inv : F * F = 1)
    (skew : ‖F - star F‖ ≤ 2*u) (h : u^2 = 25*81/(144*392)) :
    ‖F‖^2 < 35/24 := by
  have q := square inv skew
  by_contra! big
  have hq : (‖F‖^2 - 1)^2 ≤ (2*u*‖F‖)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have hf : (2*u*‖F‖)^2 = (25*81/(36*392))*‖F‖^2 := by
    rw [mul_pow, mul_pow, h]
    ring
  rw [hf] at hq
  nlinarith [sq_nonneg (‖F‖^2 - 35/24)]

#print axioms square
#print axioms root
#print axioms finite
end TiltedCall
