import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/- The two edge masses use the same Fourier envelope on opposite complex shifts.
The vector comparison is for a product dilation, with no projection onto success. -/
namespace OppositeStripCost

open Real

theorem frequency (x : ℝ) :
    1 - x ^ 2 / 8 ≤ exp (-(x ^ 2) / 8) ∧
    exp (-(x ^ 2) / 8) * cosh (x / 2) ≤ 1 := by
  constructor
  · linarith [add_one_le_exp (-(x ^ 2) / 8)]
  · calc
      _ ≤ exp (-(x ^ 2) / 8) * exp ((x / 2) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le
      _ = 1 := by rw [← exp_add, show -(x ^ 2) / 8 + (x / 2) ^ 2 / 2 = 0 by ring,
        exp_zero]

theorem absorb (m b h c s : ℝ)
    (hMass : 1 - m ≤ b) (hIntegrated : m - s ≤ h * c) :
    1 - s ≤ b + h * c := by linarith

/-- Use the normalization of a Hermitian input-output test with two equal corners. -/
theorem test (a b ε : ℝ) (ha : 1 - ε ≤ a) (hb : a = (b + b) / 2) :
    1 - b ≤ ε := by linarith

theorem vector (δ t n s e : ℝ) (h0 : 0 ≤ t) (h1 : 1 - s ≤ δ)
    (hr : 1 - e ≤ 2 * (1 - s) * t + n) :
    2 - 2 * e ≤ 4 * δ * t + 2 * n := by
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

/-- The unrounded multiplier for the finite kernel budget decays cubically
once the information bound is exp (-x). -/
theorem weightedTail (x : ℝ) (hx : 0 < x) :
    exp (-x) * sinh x / (x * (1 + x ^ 2 / π ^ 2)) ≤ π ^ 2 / (2 * x ^ 3) := by
  have h : exp (-x) * sinh x ≤ 1 / 2 := by
    rw [sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, neg_add_cancel, exp_zero]
    nlinarith [sq_nonneg (exp (-x))]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have k := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * x ^ 3 by positivity)
  apply k.trans
  field_simp
  nlinarith [mul_nonneg hx.le (sq_nonneg Real.pi)]

end OppositeStripCost
