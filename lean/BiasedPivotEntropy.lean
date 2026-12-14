import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BiasedPivotEntropy

private theorem rise (l y t : ℝ) (hl : 0 ≤ l) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    (l+t*y)^k - l^k ≤ t*(l+y)^k := by
  have h : l+t*y ≤ l+y := by nlinarith
  have ha : 0 ≤ l+t*y := add_nonneg hl (mul_nonneg ht hy)
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hl
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h k) (mul_nonneg ht hy)
    rw [pow_succ, pow_succ, pow_succ]
    linarith

-- A three-coordinate Cauchy estimate allowing a subunit norm budget t.
theorem disk (a b c z s x y v t : ℝ) (hv : 0 ≤ v) (ht : 0 < t)
    (budget : a^2+b^2+c^2 ≤ t^2) (biased : v*t ≤ a*z+s*b*x+s*c*y) :
    v^2 ≤ z^2+s^2*(x^2+y^2) := by
  have h : 0 ≤ z^2+s^2*(x^2+y^2) :=
    add_nonneg (sq_nonneg z) (mul_nonneg (sq_nonneg s) (add_nonneg (sq_nonneg x) (sq_nonneg y)))
  have q := pow_le_pow_left₀ (mul_nonneg hv ht.le) biased 2
  have hq := mul_le_mul_of_nonneg_right budget h
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  nlinarith only [q, hq, sq_nonneg (a*s*x-b*z), sq_nonneg (a*s*y-c*z),
    sq_nonneg (b*s*y-c*s*x)]

-- v, y and z are absolute values. x is the signed Bloch coordinate
-- parallel to the mean, with the latter equal to m.
theorem replacement (a b c x y z s m v : ℝ)
    (hs : 0 ≤ s) (hs' : s^2 ≤ 1) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : x^2+y^2+z^2 ≤ 1)
    (cost : 0 < 1-s*b*m)
    (budget : a^2+b^2+c^2 ≤ (1-s*b*m)^2)
    (bias : v ≤ a*z+s*b*|x-m|+s*c*y) (k : ℕ) :
    (v^2)^(k+1) - (z^2)^(k+1) ≤ s^2*(1+m^2-2*m*x) := by
  let X := 1+m^2-2*m*x
  change _ ≤ s^2*X
  have hX : z^2+(x-m)^2+y^2 ≤ X := by unfold X; linarith
  have hX0 : 0 ≤ X := by nlinarith [sq_nonneg (x-m)]
  have z1 : z^2 ≤ 1 := by nlinarith
  by_cases sm : X ≤ 1
  · have h0 := disk a b c z s |x-m| y v (1-s*b*m) hv cost budget
      (by nlinarith [mul_nonneg hv (mul_nonneg (mul_nonneg hs hb) hm)])
    rw [sq_abs] at h0
    have h1 : v^2 ≤ z^2+s^2*(X-z^2) := by
      linarith [mul_le_mul_of_nonneg_left hX (sq_nonneg s)]
    have h2 : 0 ≤ X-z^2 := by nlinarith [sq_nonneg (x-m)]
    have hp := pow_le_pow_left₀ (sq_nonneg _) h1 (k+1)
    have hr := rise (z^2) (X-z^2) (s^2) (sq_nonneg _) h2 (sq_nonneg _) hs' (k+1)
    rw [show z^2+(X-z^2) = X by ring] at hr
    have hx' : X^(k+1) ≤ X := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hX0 (pow_le_one₀ hX0 sm)
    linarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg s)]
  have big : 1 < X := lt_of_not_ge sm
  have mx : x ≤ m := by
    by_contra! h
    unfold X at big
    nlinarith
  by_cases ord : v^2 ≤ z^2
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) ord _)).trans
      (mul_nonneg (sq_nonneg _) hX0)
  have hzv : z^2 ≤ v := by nlinarith
  have hsx : 0 ≤ s^2*X := mul_nonneg (sq_nonneg _) hX0
  by_cases full : 1 ≤ s^2*X
  · have h1 : v^2 ≤ 1 := by nlinarith
    linarith [pow_le_one₀ (n := k+1) (sq_nonneg v) h1, pow_nonneg (sq_nonneg z) (k+1)]
  let q := max (m-x-m*v) 0
  rw [abs_of_nonpos (sub_nonpos.mpr mx)] at bias
  have q0 : 0 ≤ q := le_max_right _ _
  have q1 : m-x-m*v ≤ q := le_max_left _ _
  have h0 := disk a b c z s q y v (1-s*b*m) hv cost budget
    (by linarith [mul_le_mul_of_nonneg_left q1 (mul_nonneg hs hb)])
  have h2 : q^2-x^2 ≤ (1-z^2)*(X-1) := by
    have ht : (1-v)*(X-1) ≤ (1-z^2)*(X-1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    apply le_trans _ ht
    by_cases hq : m-x-m*v ≤ 0
    · rw [show q = 0 from max_eq_right hq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr big.le)]
    rw [show q = m-x-m*v from max_eq_left (le_of_not_ge hq)]
    unfold X
    linarith [mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hv')) (sq_nonneg m)]
  have h3 : y^2+q^2 ≤ (1-z^2)*X := by linarith
  have h4 : v^2 ≤ z^2+s^2*X*(1-z^2) := by
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg s)]
  have h5 := rise (z^2) (1-z^2) (s^2*X) (sq_nonneg z) (by linarith)
     hsx (le_of_not_ge full) (k+1)
  rw [show z^2+(1-z^2) = 1 by ring, one_pow, mul_one] at h5
  linarith [pow_le_pow_left₀ (sq_nonneg _) h4 (k+1)]

#print axioms replacement
end BiasedPivotEntropy
