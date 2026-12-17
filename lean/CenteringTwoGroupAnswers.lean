import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChoosingTwoMasks

/-- Replace a step of imbalance μ and mismatch p by the symmetric step
with mismatch 1/2. Convexity pays for adding zero-mean noise. The
Lipschitz loss from the imbalance is paid by the mean drift. -/
theorem singleStep (l c r p μ α β : ℝ)
    (lip₁ : r - l ≤ 2) (lip₂ : l - r ≤ 2)
    (cv : 2*c ≤ l+r)
    (hp : 2*p ≤ 1) (defm : 2*μ = α-β)
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    (p-μ)/2*l + (1-p)*c + (p+μ)/2*r - (α+β)/2 ≤
      l/4 + c/2 + r/4 := by
  have h : 2*μ*(r-l) ≤ 2*(α+β) := by
    rw [defm]
    nlinarith only [mul_le_mul_of_nonneg_left lip₁ ha, mul_le_mul_of_nonneg_left lip₂ hb]
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr cv)]

/-- Holding the mean fixed, the centered objective only increases with
mismatch probability. -/
theorem increase (l c r p q μ : ℝ) (cv : 2*c ≤ l+r) (hp : p ≤ q) :
    (p-μ)/2*l + (1-p)*c + (p+μ)/2*r ≤
      (q-μ)/2*l + (1-q)*c + (q+μ)/2*r := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr cv)]

theorem exactCentered (p μ : ℝ)
    (hm : 0 ≤ μ) (hm' : μ ≤ 1) :
    (p-μ)/2*|-1-μ| + (1-p)*|0-μ| + (p+μ)/2*|1-μ| =
      9/16 - (μ-1/4)^2 - (1/2-p)*(1-μ) := by
  rw [abs_of_nonpos (show -1 - μ ≤ 0 by linarith), abs_of_nonpos (show 0 - μ ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ 1 - μ by linarith)]
  ring

theorem highContrastLoss (p μ α β ε : ℝ)
    (hp : p ≤ 1/2) (hm : 0 ≤ μ) (hm' : μ ≤ 1)
    (he : 0 ≤ ε) (hβ : 0 ≤ β) (defm : 2*μ = α-β)
    (hgood : 9/16 - ε^2 ≤ (p-μ)/2*|-1-μ| + (1-p)*|0-μ| + (p+μ)/2*|1-μ|) :
    p - (α+β)/2 ≤ 1/4+ε := by
  rw [exactCentered p μ hm hm'] at hgood
  have hh : (μ-1/4)^2 ≤ ε^2 := by
    linarith only [hgood, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm')]
  by_contra! bad
  have split : 1/4 - μ > ε := by linarith
  have aux := mul_pos (show 0 < 1/4-μ-ε by linarith)
    (show 0 < 1/4-μ+ε by linarith)
  nlinarith only [aux,hh]

/-- Let h be the probability that the partially observed bin contains
any live trial. For one or two completions the centered contribution
takes this form. A gain g in genuine separation uses up at least g of
the possible imbalance. -/
theorem eligible (p μ h g : ℝ)
    (hp : p ≤ 1/2) (hh : 0 ≤ h)
    (hh' : 3*h ≤ 2) (hg : 0 ≤ g) (hb : g + μ ≤ 1/2) :
    p + μ*(1 - h*(p+μ)) ≤
      1-h/2 - (1-3*h/2)*g - h*g^2 := by
  have r : 0 ≤ 1-h*μ := by
    nlinarith only [hb,hg,hh',hh]
  have d : 0 ≤ 1-h*(1+μ-g) := by
    nlinarith only [hb,hh,hh',hg,mul_nonneg hh hg]
  have charge := mul_nonneg (sub_nonneg.mpr hb) d
  have extra := mul_nonneg (sub_nonneg.mpr hp) r
  linarith only [charge,extra]

/-- Sensitivity to the joint law of the two replies, keeping their
two one-dimensional means fixed. -/
theorem commonDraw :
    (3/4 : ℝ)* (1/2) + (1/4)*(1/2) = 1/2 ∧
    (1/2:ℝ)+(1-1/2)*(1/4)-(1/4)^2 = 9/16 ∧
    (1/4:ℝ)+(1-1/4)*(1/4)-(1/4)^2 = 3/8 := by
  constructor
  · ring
  constructor <;> ring

#print axioms commonDraw
#print axioms eligible
#print axioms singleStep
#print axioms increase
#print axioms exactCentered
#print axioms highContrastLoss
end ChoosingTwoMasks
