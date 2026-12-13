import Mathlib.Tactic

namespace PrivateSitesAcrossTwoPrismHubs

noncomputable def vacant (Y B s e : ℝ) : ℝ :=
  Y*B*(1+s+2*s*e)/(1+B*s*e+Y*B*s*(1+e))

/-- With only the opposite hub restored, T is the total weight.
    With both deleted, u is the weight of the whole group vacant.
    s and e are successive conditional probabilities, not marginals. -/
theorem restore {Y B s e T u : ℝ}
    (hy : 0 ≤ Y) (hb : 0 ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e)
    (ht : 0 < T) (hu : 0 ≤ u) (h : Y*B*T = u*(1+B*s*e)) :
    u*(1+s+2*s*e)/(T+u*s*(1+e)) = vacant Y B s e := by
  unfold vacant
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(1+s+2*s*e)*h

theorem floor {Y B s e : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (hs : 0 ≤ s) (he : 0 ≤ e) (top : Y ≤ 1) (cap : B ≤ 1) :
    Y*B ≤ vacant Y B s e := by
  have h := mul_le_of_le_one_left hb top
  have r : 0 ≤ (1-Y*B)+e*((1-B)+(1-Y*B)) := by
    have a := sub_nonneg.mpr (h.trans cap)
    have b := sub_nonneg.mpr cap
    positivity
  unfold vacant
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hy hb) hs) r]

/-- The maximum is the single-private-contact formula. -/
theorem envelope {Y B s e : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (hs : 0 ≤ s) (he : 0 ≤ e) (top : Y ≤ 1) (cap : B ≤ 1)
    (sc : s ≤ 1) (ec : e ≤ 1) :
    vacant Y B s e ≤ Y*B*(1+3*s)/(1+B*s+2*s*B*Y) := by
  have r : 0 ≤ 2*(1-B)+B*(1-Y)*(1-s) := by
    have a := sub_nonneg.mpr cap
    have b := sub_nonneg.mpr top
    have c := sub_nonneg.mpr sc
    positivity
  unfold vacant
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hy hb) hs)
    (sub_nonneg.mpr ec)) r]

/-- The sign of the product error depends on all four cells. -/
theorem product_gap {a b c d : ℝ} (h : 0 < a+b+c+d) :
    a - (a+b)*(a+c)/(a+b+c+d) = (a*d-b*c)/(a+b+c+d) := by
  field_simp
  ring

#print axioms restore
#print axioms floor
#print axioms envelope
#print axioms product_gap

end PrivateSitesAcrossTwoPrismHubs
