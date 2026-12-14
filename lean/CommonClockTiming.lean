import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CommonClockTiming

/-- Compare two unrounded powers via the square root of incoming energy.
No positive lower bound on the energy is needed for this direction. -/
theorem ordered {x y a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x^2 ≤ 179) (yu : y^2 ≤ 179)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eqx : a^2 = 956 - x^2) (eqy : b^2 = 956 - y^2)
    (hxy : x ≤ y) :
    |x*a-y*b| ≤ 773/25 * |x-y| := by
  have order := (sq_le_sq₀ hx hy).mpr hxy
  have hba : b ≤ a := (sq_le_sq₀ hb ha).mp (by linarith)
  have bcap : b ≤ 773/25 := (sq_le_sq₀ hb (by norm_num : (0 : ℝ) ≤ 773/25)).mp
    (by nlinarith [sq_nonneg y])
  have hab : x*a ≤ y*b := by
    apply (sq_le_sq₀ (mul_nonneg hx ha) (mul_nonneg hy hb)).mp
    rw [mul_pow, mul_pow, eqx, eqy]
    nlinarith only [mul_nonneg (sub_nonneg.mpr order)
      (show 0 ≤ 956-x^2-y^2 by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hxy)]
  nlinarith only [mul_le_mul_of_nonneg_left hba hx,
                 mul_le_mul_of_nonneg_right bcap (sub_nonneg.mpr hxy)]

/-- Independent errors in all 1,134 timings leave the nearest integer z fixed
given the certified center margin and root-energy variation. -/
theorem commonClock (x y a b s t z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x^2 ≤ 179) (yu : y^2 ≤ 179)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eqx : a^2 = 956 - x^2) (eqy : b^2 = 956 - y^2)
    (variation : |x-y| ≤ (669/50) * 179 * 1134 / 2^53)
    (time : |s-t| ≤ 1/2^53) (cap : |s| ≤ 6401)
    (margin : |s*(x*a)-z| ≤ 1/2 - 1/2^14 + 1/2^56) :
    |t*(y*b)-z| < 1/2 := by
  have h : |x*a-y*b| ≤ 773/25 * |x-y| := by
    rcases le_total x y with hxy | hyx
    · exact ordered hx hy xu yu ha hb eqx eqy hxy
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact ordered hy hx yu xu hb ha eqy eqx hyx
  have q : |y*b| ≤ 478 := by
    rw [abs_of_nonneg (mul_nonneg hy hb)]
    nlinarith [sq_nonneg (y-b)]
  have left := mul_le_mul cap h (abs_nonneg _) (by norm_num)
  have right := mul_le_mul time q (abs_nonneg _) (by positivity)
  rw [← abs_mul] at left right
  have tri := abs_sub_le (s*(x*a)) (s*(y*b)) (t*(y*b))
  rw [← mul_sub, ← sub_mul, abs_sub_comm (s*(x*a)) (t*(y*b))] at tri
  linarith only [tri, left, right, variation, margin,
    abs_sub_le (t*(y*b)) (s*(x*a)) z]

#print axioms ordered
#print axioms commonClock

end CommonClockTiming
