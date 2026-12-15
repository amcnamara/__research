import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Compare the two logarithm arguments on opposite sides of one half.
Here n is the rank of the flat projector in the aligned comparison. -/
namespace TwoSlopesOfANoisyReturn

theorem opposite {n t : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hu : t < 1) :
    (n+1)^2 ≤ (n/t-(n-1)) * (n/(1-t)-(n-1)) := by
  have he : 0 < 1-t := sub_pos.mpr hu
  have hh : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hh' : 0 ≤ n*(1-2*t)^2/(t*(1-t)) :=
    div_nonneg (mul_nonneg hh.le (sq_nonneg _)) (mul_pos ht he).le
  calc
    _ ≤ (n+1)^2 + n*(1-2*t)^2/(t*(1-t)) := le_add_of_nonneg_right hh'
    _ = _ := by
      field_simp
      ring

/-- For each positive spectral integration variable the derivative of the
entropy difference in the common determinant is nonnegative. -/
theorem ordered {x u v d : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (hd : 0 ≤ d) (huv : u ≤ v) :
    1 / (x^2+v*x+d) ≤ 1 / (x^2+u*x+d) := by
  have hy : 0 < x^2+u*x+d :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pow_pos hx 2)
      (mul_nonneg hu hx.le)) hd
  exact one_div_le_one_div_of_le hy
    (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right huv hx.le) _) _)

end TwoSlopesOfANoisyReturn
#print axioms TwoSlopesOfANoisyReturn.opposite
#print axioms TwoSlopesOfANoisyReturn.ordered
