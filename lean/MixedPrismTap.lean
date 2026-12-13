import SpacedPrismFlags

namespace MixedPrismTap

variable {I : Type} [Fintype I]

/-- The weights sum to one over *all* inactive suffixes. A forced absence
    has q = l = 0 and still receives its share of the mass. -/
theorem mean (p w q l : I → ℝ) (r k : ℝ)
    (pr : 1 ≤ r) (s : ∑ i, p i = 1)
    (mass : ∀ i, 0 ≤ p i ∧ p i ≤ k * w i)
    (body : ∀ i, 0 ≤ l i ∧ q i ≤ 1 ∧ 1 + q i ≤ r * (1 + l i)) :
    (∑ i, p i * q i) ≤ min 1 (r - 1 + r * k * ∑ i, w i * l i) := by
  apply le_min
  · refine le_trans ?_ s.le
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (mass i).1 (body i).2.1
  · calc
      _ ≤ ∑ i, ((r - 1) * p i + r * k * (w i * l i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        linarith only [mul_le_mul_of_nonneg_left (body i).2.2 (mass i).1,
          mul_le_mul_of_nonneg_right (mass i).2
            (mul_nonneg (show 0 ≤ r by linarith) (body i).1)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s, mul_one]

/-- Interpolate the two available upper bounds with *constant* coefficients. -/
theorem cap (r k y : ℝ) (h : 1 ≤ r) (b : r ≤ 7/4) :
    min 1 (r - 1 + r*k*y) ≤ 6/7 + k*y := by
  have p : 0 < r := by linarith
  have t := min_le_right (1:ℝ) (r - 1 + r*k*y)
  have u := min_le_left (1:ℝ) (r - 1 + r*k*y)
  apply le_of_mul_le_mul_left _ p
  linarith only [b,t,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]

/-- The common marked vacancy leaves at most three deletions per ratio. -/
theorem width (a c : ℝ) (pa : 1 ≤ a) (ac : a ≤ c)
    (b : c ≤ 1 + 6/7 + (14483/8390)^3 * (a - 1)) :
    (1/a - 1/c)/2 + 2/4096 < 24519/100000 := by
  have hh : 0 < (227/100:ℝ)^2 - 1 - 6/7 := by norm_num
  have k : (14483/8390:ℝ)^3 ≤ (227/100)^2 := by norm_num
  have s : c ≤ (227/100)^2 * a - ((227/100)^2 - 1 - 6/7) := by
    linarith only [b,mul_le_mul_of_nonneg_right k (sub_nonneg.mpr pa)]
  have w := SpacedPrismFlags.spaced_width _ _ _ _ (by linarith) ac hh s
  linarith only [w]

#print axioms mean
#print axioms cap
#print axioms width
end MixedPrismTap
