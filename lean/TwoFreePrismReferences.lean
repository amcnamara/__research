import Mathlib.Tactic

namespace TwoFreePrismReferences

/-- No positivity assumption on the two tested residuals. -/
theorem geometric {A B x y X Y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hX : 0 < X) (hY : 0 < Y)
    (left : A/x ≤ B/X) (right : A/y ≤ B/Y) :
    A / Real.sqrt (x*y) ≤ B / Real.sqrt (X*Y) := by
  rw [div_le_div_iff₀ hx hX] at left
  rw [div_le_div_iff₀ hy hY] at right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have m : (A * Real.sqrt (X*Y))^2 = A*X * (A*Y) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have n : (B * Real.sqrt (x*y))^2 = B*x * (B*y) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  by_cases ha : 0 ≤ A
  · have hb : 0 ≤ B := nonneg_of_mul_nonneg_left ((mul_nonneg ha hX.le).trans left) hx
    have le := mul_le_mul left right (mul_nonneg ha hY.le) (mul_nonneg hb hx.le)
    exact le_of_sq_le_sq (m.trans_le (le.trans_eq n.symm)) (by positivity)
  · have an := le_of_not_ge ha
    by_cases hb : 0 ≤ B
    · exact (mul_nonpos_of_nonpos_of_nonneg an (by positivity)).trans (by positivity)
    have bn := le_of_not_ge hb
    have le := mul_le_mul (neg_le_neg left) (neg_le_neg right)
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg bn hy.le))
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg an hX.le))
    rw [neg_mul_neg,neg_mul_neg] at le
    apply le_of_neg_le_neg
    apply le_of_sq_le_sq
    · rw [neg_sq,neg_sq,m,n]
      exact le
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg an (by positivity))

/-- Endpoint occupation odds increase from x,y to X,Y while the candidate
    probability t stays fixed. -/
theorem decrease {x X y Y t : ℝ} (hx : 0 ≤ x) (h : x ≤ X) (k : y ≤ Y)
    (cap : Y ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t*(1+X+Y))/(1+X) ≤ (1-t*(1+x+y))/(1+x) := by
  have hX := hx.trans h
  have m : 0 ≤ 1-t*Y := sub_nonneg.mpr ((mul_le_of_le_one_right ht cap).trans ht')
  have a := mul_nonneg m (sub_nonneg.mpr h)
  have b := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr k)) (show 0 ≤ 1+X by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [a,b]

#print axioms geometric
#print axioms decrease

end TwoFreePrismReferences
