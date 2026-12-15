import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The scalar stability used after the two GUE derivative calculations. -/
namespace CoupledResolventStability

/-- x,y are the extreme eigenvalues of the positive marginal; r is any
eigenvalue in between. The two extremal inequalities suffice. -/
theorem interval {t m e x y r : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hxr : x ≤ r) (hry : r ≤ y)
    (lower : 1 - e ≤ x * (t + y)) (upper : y * (t + x) ≤ 1 + e)
    (root : m * (t + m) = 1) : |r - m| ≤ 3*e/t := by
  have hxy := hxr.trans hry
  have spread : (y-x)*t ≤ 2*e := by nlinarith
  have right : (x-m)*t ≤ e := by
    rcases le_total x m with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le) he
    · nlinarith [mul_le_mul_of_nonneg_right hxy hx, mul_self_le_mul_self hm h,
        mul_le_mul_of_nonneg_right hxy ht.le]
  have left : (m-y)*t ≤ e := by
    rcases le_total m y with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le) he
    · have hy := hx.trans hxy
      nlinarith [mul_le_mul_of_nonneg_right hxy hy, mul_self_le_mul_self hy h,
        mul_le_mul_of_nonneg_right hxy ht.le]
  rw [le_div_iff₀ ht, show |r-m| * t = |(r-m)*t| by rw [abs_mul, abs_of_pos ht]]
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right hxr ht.le],
                    by nlinarith [mul_le_mul_of_nonneg_right hry ht.le]⟩

/-- Distance from either coupled denominator to zero after the scalar step. -/
theorem denominator {t m n : ℝ} (hn : n ≤ 1)
    (root : m * (t + m) = 1) (hm : 0 ≤ m) (ht : 0 < t) :
    t/2 ≤ t + m - n := by
  by_contra! h
  have h1 : t + 2*m < 2 := by linarith
  have h2 : (t+2*m)^2 < 4 := by nlinarith [mul_pos (show 0 < t+2*m by linarith) (sub_pos.mpr h1)]
  nlinarith [sq_nonneg t]

#print axioms interval
#print axioms denominator
end CoupledResolventStability
