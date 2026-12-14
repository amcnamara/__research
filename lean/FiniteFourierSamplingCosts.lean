import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FiniteFourier

theorem adjusted (l p w t : ℝ) (hl : 0 < l) (ht : 0 < t)
    (hp : 0 ≤ p) (bound : |w| ≤ 2) (price : 2*l*p ≤ t) :
    0 ≤ (1-l*p*w/t)/2 ∧ (1-l*p*w/t)/2 ≤ 1 ∧
    t * ((1-l*p*w/t)/2) = (t-l*p*w)/2 := by
  have non := mul_nonneg hl.le hp
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  have up : l*p*w / t ≤ 1 := by
    apply (div_le_iff₀ ht).mpr
    linarith [mul_le_mul_of_nonneg_left hi non]
  have down : -1 ≤ l*p*w/t := by
    apply (le_div_iff₀ ht).mpr
    linarith [mul_le_mul_of_nonneg_left lo non]
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp
  ring

theorem rounded_square (x y e δ z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (herr : |x-y| ≤ e) (rounding : |y^2-z| ≤ δ) :
    |x^2-z| ≤ 2*e+δ := by
  have h := abs_add_le x y
  have b : |x+y| ≤ 2 := by linarith
  calc
    _ = |(x-y)*(x+y)+(y^2-z)| := by ring_nf
    _ ≤ |(x-y)*(x+y)|+|y^2-z| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, mul_comm 2]
      exact add_le_add (mul_le_mul herr b (abs_nonneg _) (le_trans (abs_nonneg _) herr)) rounding

theorem finite_gap (p hits publicFail hidden : ℝ) (hp : 0 < p)
    (h : p/8 - p/128 ≤ hits) (f : publicFail ≤ p/64)
    (q : hidden ≤ p/32+p/64) :
    0 < hits-publicFail ∧ hidden < (2/3)*hits := by
  constructor <;> linarith

#print axioms adjusted
#print axioms rounded_square
#print axioms finite_gap
end FiniteFourier
