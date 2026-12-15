import Mathlib.Tactic

/-!
Scalar steps for a bounded test of a private verifier view.
All quantities are real. The randomized sampler construction is external.
-/

namespace PrivateTapeClippedTest

/-- Even if an answer has no honest path, use the capped value. -/
noncomputable def score (k d t : ℝ) : ℝ :=
  if t = 0 then 1 else min (k * d / t) 1

/-- Linear lower estimate on the weighted accepting set. Use r = 1/b. -/
theorem lower (k d t r : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hr : 2*k*r ≤ 1) :
    k * (2*r*d - r^2*t) ≤ d * score k d t := by
  have hm : k * (2*r*d - r^2*t) ≤ d := by
    nlinarith [mul_le_mul_of_nonneg_right hr hd,
      mul_nonneg (mul_nonneg hk (sq_nonneg r)) ht]
  unfold score
  split_ifs with h
  · simpa only [mul_one] using hm
  · rcases min_choice (k*d/t) 1 with e | e
    · rw [e, ← mul_div_assoc]
      apply (le_div_iff₀ (lt_of_le_of_ne ht (Ne.symm h))).mpr
      nlinarith [mul_nonneg hk (sq_nonneg (d-r*t))]
    · simpa only [e, mul_one] using hm

/-- Real data pays at most one half in expectation when the
mean of f is at most one. -/
theorem ratio_upper (f : ℝ) (hf : 0 ≤ f) : f / (1+f) ≤ (1+f)/4 := by
  apply (div_le_iff₀ (by linarith : 0 < 1+f)).mpr
  nlinarith [sq_nonneg (f-1)]

/-- The normalized score is large on the synthetic path law.
Summing gives one half plus one quarter of triangular discrimination. -/
theorem ratio_exact (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    d * (d / (d+t)) = (3*d-t)/4 + ((d-t)^2 / (d+t))/4 := by
  by_cases h : d+t = 0
  · have h1 : d = 0 := by linarith
    have h2 : t = 0 := by linarith
    simp [h1, h2]
  · field_simp
    ring

def clip (w : ℝ) : ℝ := max 0 (min 1 w)

private theorem projects (w u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (u-clip w)^2 ≤ (u-w)^2 := by
  unfold clip
  by_cases h : w ≤ 0
  · rw [min_eq_right (show w ≤ 1 by linarith), max_eq_left h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu h]
  have h0 : 0 ≤ w := by linarith
  by_cases h' : w ≤ 1
  · rw [min_eq_right h', max_eq_right h0]
  · have h1 : 1 ≤ w := by linarith
    rw [min_eq_left h1, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h1)]

/-- One step, also for a realized random loss on the observed path. -/
theorem step (w u g a : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hg : |g| ≤ 1) :
    2*a*(u-w)*g ≤ (u-w)^2-(u-clip (w+a*g))^2 + a^2 := by
  have h : g^2 ≤ 1 := by
    rcases abs_le.mp hg with ⟨lo,hi⟩
    nlinarith
  nlinarith [projects (w+a*g) u hu hu', mul_le_mul_of_nonneg_left h (sq_nonneg a)]

#print axioms lower
#print axioms ratio_upper
#print axioms ratio_exact
#print axioms step

end PrivateTapeClippedTest
