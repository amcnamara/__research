import Mathlib.Tactic

/-!
Private-tape view comparison. The conditional Bernoulli loss is bounded
pointwise, so taking expectation uses only the joint inversion guarantee.
-/

namespace PrivateTapeLogLoss

private theorem oneTerm (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q) :
    s * Real.log (s/q) ≤ s * (s/q - 1) := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hq)) hs

/-- Relative entropy is bounded by the chi-square divergence, including
deterministic choices for the true bit. -/
theorem bernoulli (s q : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (hq : 0 < q) (hq' : q < 1) :
    s * Real.log (s/q) + (1-s) * Real.log ((1-s)/(1-q)) ≤ (s-q)^2 / (q*(1-q)) := by
  refine (add_le_add (oneTerm s q hs hq)
    (oneTerm (1-s) (1-q) (sub_nonneg.mpr hs') (sub_pos.mpr hq'))).trans ?_
  have h : 0 < 1-q := by linarith
  apply le_of_eq
  field_simp
  ring

/-- Using the predicted bit except with probability twice a,
when a fair bit is used. If the expected absolute error is at most
a squared, the expected loss is at most eight times a. -/
theorem smoothed (s p a : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (ha' : a ≤ 1/2)
    (q : ℝ) (h : q = (1 - 2*a)*p + a) :
    a * (s * Real.log (s/q) + (1-s) * Real.log ((1-s)/(1-q))) ≤
      4 * (|s-p| + a^2) := by
  have lo : a ≤ q := by nlinarith
  have hi : q ≤ 1-a := by nlinarith
  have pos : 0 < q := by linarith
  have neg : q < 1 := by linarith
  have hpq : (p-q)^2 ≤ a^2 := by
    have u : -a ≤ p-q := by nlinarith
    have v : p-q ≤ a := by nlinarith
    nlinarith
  have hsp : (s-p)^2 ≤ |s-p| := by
    have u : |s-p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (s-p), abs_nonneg (s-p)]
  have hden : a/2 ≤ q*(1-q) := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have hsq : (s-q)^2 ≤ 2*(|s-p|+a^2) := by nlinarith [sq_nonneg (s-p-(p-q))]
  refine (mul_le_mul_of_nonneg_left (bernoulli s q hs hs' pos neg) ha.le).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (show 0 < q*(1-q) by linarith)).mpr
  have hn : 0 ≤ |s-p| + a^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hden hn, mul_le_mul_of_nonneg_left hsq ha.le]

#print axioms bernoulli
#print axioms smoothed

end PrivateTapeLogLoss
