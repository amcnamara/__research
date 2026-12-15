import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Paired evaluations in the disk instead of taking the worse direction
separately at each point. r is an absolute radius and c a boundary cosine. -/
namespace TwoPoissonKernels

theorem paired {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (lo : -1 ≤ c) (hi : c ≤ 1) :
    ((1-r^2)/(1+r^2-2*r*c)+(1-r^2)/(1+r^2+2*r*c))/2 ≤
      (1+r^2)/(1-r^2) := by
  have hm : 0 < (1-r)^2 := pow_pos (sub_pos.mpr hr') _
  have ha : 0 < 1+r^2-2*r*c := by
    linarith [mul_nonneg hr (sub_nonneg.mpr hi)]
  have hb : 0 < 1+r^2+2*r*c := by
    linarith [mul_nonneg hr (sub_nonneg.mpr lo)]
  have hd : 0 < 1-r^2 := by
    linarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
  have hc : 0 ≤ 1-c^2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_add_div _ _ ha.ne' hb.ne',
      div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos ha hb) hd]
  linear_combination 8*mul_nonneg (mul_nonneg (sq_nonneg r)
    (show 0 ≤ 1+r^2 by linarith [sq_nonneg r])) hc

end TwoPoissonKernels
#print axioms TwoPoissonKernels.paired
