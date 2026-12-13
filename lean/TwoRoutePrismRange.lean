import Mathlib.Tactic

/- Range of a marked rotation after circuit equality and deletion of its
   one or two flags. All weights are ratios to the all-inactive event. -/
namespace TwoRoutePrism

open Real

noncomputable def emptyWidth (a t : ℝ) := 1 / (1+t*a) - 1 / (1+a)
noncomputable def activeWidth (x y t : ℝ) := x / (1+x+t*y) - t*x / (1+t*x+y)

theorem empty_cover {a ℓ : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ ℓ) :
    1 / (1+ℓ) - 1 / (1+a) ≤ (1:ℝ)/2 ↔ a-1 ≤ (a+3)*ℓ := by
  have u : 0 < 1+a := by positivity
  have v : 0 < 1+ℓ := by positivity
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- At one other neighbor the interval 4/3 < a < 3/2 is excluded by dyadic activities. -/
theorem one_contact {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 4/3 ∨ 3/2 ≤ a) :
    emptyWidth a (1/2) ≤ 6/35 := by
  unfold emptyWidth
  have u : 0 < 1+a := by positivity
  have v : 0 < 1+1/2*a := by positivity
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rcases h with h|h
  · nlinarith [mul_nonneg (show 0 ≤ 4-3*a by linarith) (show 0 ≤ 3-2*a by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 3*a-4 by linarith) (show 0 ≤ 2*a-3 by linarith)]

/-- If both marked endpoints have at most d other neighbors, use t = 2^(-d). -/
theorem empty_width {a t : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2)
    (ht : 0 ≤ t) (hc : t ≤ 1/4) :
    emptyWidth a t ≤ 1/(1+2*t) - 1/3 := by
  have hp : 0 ≤ 1-2*a*t := by nlinarith
  have hq : 0 ≤ 1-t := by linarith
  unfold emptyWidth
  rw [← sub_nonneg]
  calc
    _ = (2-a)*(1-t)*(1-2*a*t) / (3*(1+a)*(1+2*t)*(1+t*a)) := by
      have u : 0 < 1+a := by positivity
      have v : 0 < 1+2*t := by positivity
      have w : 0 < 1+t*a := by positivity
      field_simp
      ring
    _ ≥ 0 := div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hq) hp) (by positivity)

/-- For an active flag the worst competing activity equals its own. -/
theorem active_width {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : x ≤ 1)
    (ht : 0 ≤ t) (hc : t ≤ 1) :
    activeWidth x y t ≤ (1-t)/(2+t) := by
  have h : 0 ≤ 1-t := by linarith
  have u : 0 < 1+x+t*y := by positivity
  have v : 0 < 1+t*x+y := by positivity
  have w : 0 < 1+(1+t)*x := by positivity
  apply le_trans (b := (1-t)*x/(1+(1+t)*x))
  · unfold activeWidth
    rw [← sub_nonneg]
    calc
      _ = t*x*(1-t)*(x-y)^2 / ((1+(1+t)*x)*(1+t*x+y)*(1+x+t*y)) := by
        field_simp
        ring
      _ ≥ 0 := by positivity
  · rw [div_le_div_iff₀ w (show 0 < 2+t by positivity)]
    nlinarith [mul_nonneg h (sub_nonneg.mpr hb)]

theorem active_interval {x y a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hax : a ≤ x) (hby : b ≤ y) (ha' : t*x ≤ a) (hb' : t*y ≤ b) :
    t*x / (1+t*x+y) ≤ a / (1+a+b) ∧ a / (1+a+b) ≤ x / (1+x+t*y) := by
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul ha' hby hb ha]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hax hb' (by positivity) hx]

theorem empty_interval {x y a b ℓ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ ℓ)
    (hax : a ≤ x) (hby : b ≤ y) (h : ℓ ≤ a+b) :
    1 / (1+(x+y)) ≤ 1 / (1+a+b) ∧ 1 / (1+a+b) ≤ 1 / (1+ℓ) := by
  constructor <;> apply one_div_le_one_div_of_le <;> linarith

end TwoRoutePrism

#print axioms TwoRoutePrism.active_interval
#print axioms TwoRoutePrism.empty_interval

#print axioms TwoRoutePrism.empty_cover
#print axioms TwoRoutePrism.one_contact
#print axioms TwoRoutePrism.empty_width
#print axioms TwoRoutePrism.active_width
