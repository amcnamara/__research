import Mathlib.Tactic

namespace LastDegreeSixLayer

/-- One path step with at most four other conditional vacancy factors.
    The product of those factors is bounded below by 1/16. -/
theorem path_step (a v x y : ℝ) (ha : 0 ≤ a) (hv : 1/16 ≤ v)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    a*(y-x)/64 ≤ a*v/(1+x) - a*v/(1+y) := by
  have hx' : 0 < 1+x := by linarith
  have hy' : 0 < 1+y := by linarith
  have p : (1+x)*(1+y) ≤ 2*2 :=
    mul_le_mul (by linarith) (by linarith) hy'.le (by norm_num)
  have q : (1+x)*(1+y) ≤ 64*v := by linarith
  have r := mul_le_mul_of_nonneg_left q (mul_nonneg ha (sub_nonneg.mpr hxy))
  rw [div_sub_div _ _ hx'.ne' hy'.ne', div_le_div_iff₀ (by norm_num) (mul_pos hx' hy')]
  linarith only [r]

/-- The two marked ends have odds in [0,1]. The sum may be as high as two. -/
theorem read_gain (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 2) :
    (y-x)/9 ≤ 1/(1+x) - 1/(1+y) := by
  have hx' : 0 < 1+x := by linarith
  have hy' : 0 < 1+y := by linarith
  have p : (1+x)*(1+y) ≤ 3*3 :=
    mul_le_mul (by linarith) (by linarith) hy'.le (by norm_num)
  rw [div_sub_div _ _ hx'.ne' hy'.ne', div_le_div_iff₀ (by norm_num) (mul_pos hx' hy')]
  linarith only [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr h)]

/-- Two disjoint, identically wired root branches with vacant and occupied
    weights u and v. The edge forbids joint occupation. -/
theorem joined (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) :
    (u*v+v*u)/(u*u+u*v+v*u) = 2*v/(u+2*v) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The off and on configurations of the bank contribute vacant weights
    c and d. If c is the smaller contribution, compare to the second mode. -/
theorem compare (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc : 0 ≤ c) (hd : 0 < d)
    (he : 0 ≤ e) (hr : c ≤ e*d) :
    |2*(c*a+d*b)/(c+d+2*(c*a+d*b)) - 2*b/(1+2*b)| ≤ 2*e := by
  let D := c+d+2*(c*a+d*b)
  have hp : 0 < D := by unfold D; positivity
  have hq : 0 < 1+2*b := by positivity
  have est : d ≤ D*(1+2*b) := by
    have p : d ≤ D := by unfold D; nlinarith
    exact p.trans (le_mul_of_one_le_right hp.le (by linarith))
  have high : 2*c*(a-b) ≤ 2*c :=
    by nlinarith [mul_le_mul_of_nonneg_left (show a-b ≤ 1 by linarith) hc]
  have low : -(2*c) ≤ 2*c*(a-b) :=
    by nlinarith [mul_le_mul_of_nonneg_left (show -1 ≤ a-b by linarith) hc]
  have bound := mul_le_mul_of_nonneg_left est he
  unfold D at bound hp
  rw [div_sub_div _ _ hp.ne' hq.ne', abs_le, le_div_iff₀ (mul_pos hp hq),
      div_le_iff₀ (mul_pos hp hq)]
  constructor
  · linarith only [bound, hr, low]
  · linarith only [bound, hr, high]

#print axioms path_step
#print axioms read_gain
#print axioms joined
#print axioms compare

end LastDegreeSixLayer
