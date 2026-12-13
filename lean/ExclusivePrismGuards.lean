import Mathlib.Tactic

namespace ExclusivePrismGuards

/-- One free root with its assigned hub. A and B are the prices
    of inserting either hub relative to the doubly empty sector. -/
theorem shared {A B X : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ X)
    (vac : A ≤ X * (1+B)) (overlap : 2*A+B-1 ≤ X * (1+B)) :
    let s := A / (1+A+B)
    let t := B / (1+A+B)
    s ≤ X / (1+X) ∧ (3+X)*s+2*t ≤ 1+X := by
  dsimp only
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith

noncomputable def f (x : ℝ) : ℝ :=
  max ((3+53*x)/50) ((3+91*x)/(50*(1+x)))

private theorem charge {s x : ℝ} (h : 0 ≤ x) (hs : 0 ≤ s)
    (cap : s ≤ x/(1+x)) :
    x + (1-x)*s + 3/50*(1+x-(5+x)*s) ≤ f x := by
  rcases le_total (35-53*x) 0 with h0|h0
  · apply le_trans _ (le_max_left _ _)
    linarith only [mul_nonpos_of_nonpos_of_nonneg h0 hs]
  · apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at cap
    linarith only [mul_le_mul_of_nonneg_left cap h0]

theorem both {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (cs : s ≤ x/(1+x)) (ct : t ≤ y/(1+y))
    (left : (3+x)*s+2*t ≤ 1+x) (right : (3+y)*t+2*s ≤ 1+y) :
    x+(1-x)*s+(y+(1-y)*t) ≤ f x + f y := by
  linarith only [left, right, charge hx hs cs, charge hy ht ct]

theorem tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    (3+91*x)/(50*(1+x)) ≤ (3+91*u)/(50*(1+u)) + 88/(50*(1+u)^2)*(x-u) := by
  have residual : (3+91*u)/(50*(1+u)) + 88/(50*(1+u)^2)*(x-u)
      - (3+91*x)/(50*(1+x)) = 88*(x-u)^2/(50*(1+x)*(1+u)^2) := by
    field_simp
    ring
  rw [← sub_nonneg, residual]
  positivity

#print axioms shared
#print axioms both
#print axioms tangent
end ExclusivePrismGuards
