import Mathlib.Tactic

namespace PrivatePrismContact

noncomputable def value (Y B q : ℝ) : ℝ :=
  Y*B*(1+3*q)/(1+B*q+2*q*B*Y)

/-- D counts the graph with only the common hub restored. u is the
    base mass of the whole group vacant. Both completions of the
    other hub are legal when the private hub occurs. -/
theorem four_sectors {u Y B q D : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ Y)
    (hb : 0 ≤ B) (hq : 0 ≤ q) (hd : 0 < D)
    (law : Y*B*D = u*(1+B*q)) :
    u*(1+3*q)/(D+2*u*q) = value Y B q := by
  unfold value
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(1+3*q) * law

private theorem room {B Y : ℝ} (hb : 0 ≤ B) (hy : Y ≤ 1) (hb' : B ≤ 1) :
    0 ≤ 3-B-2*B*Y := by
  nlinarith only [mul_le_of_le_one_right hb hy, hb']

theorem floor {Y B q : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B) (hq : 0 ≤ q)
    (hy' : Y ≤ 1) (hb' : B ≤ 1) : Y*B ≤ value Y B q := by
  unfold value
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hy hb) hq) (room hb hy' hb')]

theorem envelope {y Y b B q r : ℝ}
    (hy : 0 ≤ y) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hY : y ≤ Y) (hB : b ≤ B) (hr : q ≤ r) (top : Y ≤ 1) (cap : B ≤ 1) :
    value y b q ≤ value Y B r := by
  have hY' := hy.trans hY
  have hB' := hb.trans hB
  have hr' := hq.trans hr
  refine le_trans ?_ (b := value Y B q) ?_
  · unfold value
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have pos : 0 < 1+3*q := by positivity
    have first := mul_nonneg (sub_nonneg.mpr (mul_le_mul hY hB hb hY')) pos.le
    have second := mul_nonneg (sub_nonneg.mpr hY)
        (mul_nonneg (mul_nonneg (mul_nonneg hb hB') hq) pos.le)
    linarith only [first, second]
  · unfold value
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hY' hB') (sub_nonneg.mpr hr))
      (room hB' top cap)]

/-- The positive cube root h of the private vacancy lets one
    separate the two power exponents. -/
theorem cubic {Y B r h : ℝ} (hy : 0 ≤ Y) (hb : 0 ≤ B)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (root : h^3 = Y) :
    value Y B r ≤ Y*B*(1+3*r)/(1+3*r*B*h^2) := by
  have diff : 0 ≤ 1+2*Y-3*h^2 := by
    rw [← root]
    linarith only [mul_nonneg (sq_nonneg (1-h)) (show 0 ≤ 1+2*h by positivity)]
  unfold value
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith only [mul_nonneg (mul_nonneg hr hb) diff]

#print axioms four_sectors
#print axioms floor
#print axioms envelope
#print axioms cubic
end PrivatePrismContact
