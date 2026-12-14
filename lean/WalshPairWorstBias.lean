import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace WalshPairWorstBias

/-- Complete the two squares after summing both halves of the positive mask. -/
theorem split_sum (s δ u v φ w p q : ℝ) :
    s^2/2 * (1+(1-δ)*(u^2+v^2)+(φ-δ*u*v)^2) +
    s/2 * (3+w-δ*(u^2+v^2+u*p+v*q)+δ^2*u*v*φ) - (s^2+2*s)/2 =
    s^2/2 * ((1-δ)*(u^2+v^2)+(φ-δ*u*v)^2) +
    s/4 * ((2+2*w-2*δ*(u*(u+p)+v*(v+q))+δ^2*(u^2+v^2+2*u*v*φ))
       -δ^2*(u^2+v^2)) := by
  ring

theorem bias_lower (s δ u v φ norm bias : ℝ)
    (size : 2 ≤ s) (hd : 0 ≤ δ) (small : δ ≤ 3/5) (sq : 0 ≤ norm)
    (identity : (s^2+2*s) * (bias-1/2) =
      s^2/2*((1-δ)*(u^2+v^2)+(φ-δ*u*v)^2) + s/4*(norm-δ^2*(u^2+v^2))) :
    1/2 ≤ bias := by
  have pos : 0 < s := by linarith
  have bound : 0 ≤ 2*s*(1-δ)-δ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr size) (sub_nonneg.mpr small),
      mul_nonneg hd (sub_nonneg.mpr small)]
  have result : 0 ≤ (s^2+2*s)*(bias-1/2) := by
    rw [identity]
    have h : 0 ≤ s/4*(2*s*(1-δ)-δ^2)*(u^2+v^2) +
        s^2/2*(φ-δ*u*v)^2 + s/4*norm := by positivity
    linarith only [h]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right result (by positivity))

#print axioms split_sum
#print axioms bias_lower
end WalshPairWorstBias
