import Mathlib

namespace MovingOneRow

theorem rootLoss {x : ℝ} (hx : x ≤ 1) :
    1 - Real.sqrt (1-x) ≤ (x+x^2)/2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hp := Real.sqrt_nonneg (1-x)
  generalize Real.sqrt (1-x) = y at h hp ⊢
  have prod := mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2*y+y^2 by positivity)
  rw [show x = 1-y^2 by linarith]
  linarith

/-- F is the squared chord, r is the price on the departing row.
    The forward and reverse probabilities are p and Fp. -/
theorem gain {F r p : ℝ} (hr : 0 ≤ r) (gap : r < F)
    (unit : F ≤ 1) (move : p = (F-r)/4) :
    (F-r)^2/16 ≤ F*p - r*(1-Real.sqrt (1-p)) - (1-Real.sqrt (1-F*p)) := by
  have hp : 0 ≤ p := by linarith
  have hF : 0 ≤ F := by linarith
  have bound : F*p ≤ p := by nlinarith
  have limit : p ≤ 1 := by linarith
  have loss := mul_le_mul_of_nonneg_left (rootLoss limit) hr
  have h1 := mul_le_mul_of_nonneg_right (gap.le.trans unit) (sq_nonneg p)
  have h2 : (F*p)^2 ≤ p^2 := by
    exact pow_le_pow_left₀ (mul_nonneg hF hp) bound 2
  have h3 := rootLoss (bound.trans limit)
  have h4 : (F-r)^2/16 = (F-r)*p/2 - p^2 := by rw [move]; ring
  linarith

theorem rationalRotation :
    (83739:ℝ)^2 + 11020^2 = 84461^2 ∧
    16/(3*((11020:ℝ)/84461)^2) < 313292/1000 ∧
    4/(3*((11020:ℝ)/84461)^2) < 78323/1000 := by
  norm_num

theorem inside :
    ((11020:ℝ)/84461)^2 < (4 - Real.sqrt 6 - Real.sqrt 2)/8 := by
  have a : Real.sqrt 6 < (244949:ℝ)/100000 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 2 < (1414214:ℝ)/1000000 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

end MovingOneRow

#print axioms MovingOneRow.rootLoss
#print axioms MovingOneRow.gain
#print axioms MovingOneRow.rationalRotation

#print axioms MovingOneRow.inside
