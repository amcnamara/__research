import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DeterministicTagPrefixes

theorem combine (x y a b l d z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (ha : x ≤ a) (hb : y ≤ b)
    (hl : l ≤ d * Real.sqrt (a*b))
    (hz : z ≤ x*y + l * Real.sqrt (x*y)) :
    z ≤ (1+d)*a*b := by
  have hab := mul_le_mul ha hb hy (hx.trans ha)
  have hp := mul_nonneg (hx.trans ha) (hy.trans hb)
  have h1 := mul_le_mul hl (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (by positivity)
  rw [mul_assoc, Real.mul_self_sqrt hp] at h1
  linarith

/-- Keep three terms of a binomial to avoid an analytic maximum. -/
theorem threeTerms (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x^2 + (n+2:ℝ)*x*y + (n+2:ℝ)*(n+1:ℝ)*y^2/2) * x^n ≤
    (x+y)^(n+2) := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have e := mul_nonneg
      (show 0 ≤ (n+2:ℝ)*(n+1:ℝ)*y^3/2 by positivity)
      (pow_nonneg hx n)
    rw [← pow_succ] at h
    rw [pow_succ x n]
    push_cast
    linarith

/-- Heavy true atom versus every negatively scoring word. Here t=n+1. -/
theorem adverse (x r : ℝ) (hx : 0 ≤ x) (hr : x ≤ r) (n : ℕ) :
    2 * (n+2:ℝ) * (r-x) * x^(n+1) ≤ r^(n+2) := by
  have h := threeTerms x (r-x) hx (sub_nonneg.mpr hr) n
  rw [add_sub_cancel] at h
  have sq := sq_nonneg (2*x - (n+2:ℝ)*(r-x))
  have rest : 0 ≤ (n:ℝ)*(n+2:ℝ)*(r-x)^2 := by positivity
  have price := mul_nonneg (add_nonneg sq rest) (pow_nonneg hx n)
  rw [pow_succ]
  linarith

#print axioms combine
#print axioms adverse

end DeterministicTagPrefixes
